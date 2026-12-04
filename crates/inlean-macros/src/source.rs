//! Recovering the Lean text of a macro invocation, and mapping Lean's positions back to
//! the Rust source.
//!
//! Lean is layout-sensitive and has comments, so the tokens the macro receives are not
//! enough: the text has to be exactly what is in the file. The text handed to Lean keeps
//! every character at the column it has in the Rust file, minus the indentation common to
//! all lines, so a position Lean reports maps back by adding two constants.

use inlean_codegen::Diagnostic;
use proc_macro::{Delimiter, Literal, Span, TokenStream, TokenTree};

/// A token of the block and where it is in the Rust file. Lines and columns are 1-based,
/// columns count characters, and `end` is exclusive.
pub struct Leaf {
    span: Span,
    text: String,
    start: (u32, u32),
    end: (u32, u32),
}

pub enum Spans {
    /// One entry per token of the block, in source order.
    Tokens(Vec<Leaf>),
    /// The code is inside a string literal or a file: only the literal can be pointed at.
    Whole(Span),
}

pub struct Source {
    /// The text handed to Lean.
    pub text: String,
    pub spans: Spans,
    /// The file the text is in, for messages.
    file: String,
    /// The line of the file that holds line 1 of `text`.
    first_line: u32,
    /// Characters removed from the start of every line of the file to get `text`.
    dedent: u32,
}

impl Source {
    /// `content` is the code as it is in the file, starting at 1-based column `start_col` of
    /// line `first_line`.
    fn new(content: &str, first_line: u32, start_col: u32, spans: Spans, file: String) -> Source {
        // Put the first line back at its column, then drop the indentation all lines share.
        let padded = format!("{}{content}", " ".repeat(start_col.saturating_sub(1) as usize));
        let leading_spaces = |line: &str| line.chars().take_while(|c| *c == ' ').count();
        let dedent = padded.lines().filter(|l| !l.trim().is_empty()).map(leading_spaces).min().unwrap_or(0);
        let lines: Vec<&str> = padded.split('\n').map(|l| &l[leading_spaces(l).min(dedent)..]).collect();
        Source { text: lines.join("\n"), spans, file, first_line, dedent: dedent as u32 }
    }

    /// The position in the file of a position in `text` (1-based line, 0-based column), as a
    /// 1-based line and column.
    fn file_position(&self, line: u32, col: u32) -> (u32, u32) {
        (self.first_line + line.saturating_sub(1), col + self.dedent + 1)
    }

    /// `file:line:column` of a diagnostic.
    pub fn location(&self, d: &Diagnostic) -> String {
        if d.line == 0 {
            return self.file.clone();
        }
        let (line, col) = self.file_position(d.line, d.col);
        format!("{}:{line}:{col}", self.file)
    }

    /// The spans of the first and the last token a diagnostic covers.
    pub fn spans_of(&self, d: &Diagnostic) -> (Span, Span) {
        let leaves = match &self.spans {
            Spans::Whole(span) => return (*span, *span),
            Spans::Tokens(leaves) => leaves,
        };
        let (Some(last_leaf), true) = (leaves.last(), d.line != 0) else {
            return (Span::call_site(), Span::call_site());
        };
        let start = self.file_position(d.line, d.col);
        let first = leaves.iter().find(|leaf| leaf.end > start).unwrap_or(last_leaf);
        let last = d
            .end
            .map(|(line, col)| self.file_position(line, col))
            .and_then(|end| leaves.iter().rev().find(|leaf| leaf.start < end))
            .filter(|leaf| leaf.start >= first.start)
            .unwrap_or(first);
        (first.span, last.span)
    }
}

fn position(span: Span) -> (u32, u32) {
    (span.line() as u32, span.column() as u32)
}

fn file_of(span: Span) -> String {
    span.local_file().map(|p| p.display().to_string()).unwrap_or_else(|| span.file())
}

/// Moves a position past `text`.
fn advance((mut line, mut col): (u32, u32), text: &str) -> (u32, u32) {
    for c in text.chars() {
        if c == '\n' {
            line += 1;
            col = 1;
        } else {
            col += 1;
        }
    }
    (line, col)
}

pub fn from_macro_input(input: TokenStream) -> Result<Source, String> {
    let tokens: Vec<TokenTree> = input.into_iter().collect();
    if let [TokenTree::Literal(literal)] = tokens.as_slice() {
        if let Some(contents) = string_contents(&literal.to_string()) {
            let (content, delimiter) = contents?;
            let (line, col) = position(literal.span());
            return Ok(Source::new(&content, line, col + delimiter, Spans::Whole(literal.span()), file_of(literal.span())));
        }
    }
    from_tokens(tokens)
}

/// The contents of a string literal as written, and the length of its opening delimiter.
/// `None` if `repr` is not a string literal.
fn string_contents(repr: &str) -> Option<Result<(String, u32), String>> {
    if let Some(rest) = repr.strip_prefix('r') {
        let hashes = rest.chars().take_while(|c| *c == '#').count();
        let inner = rest[hashes..].strip_prefix('"')?.strip_suffix(&"#".repeat(hashes))?.strip_suffix('"')?;
        return Some(Ok((inner.to_owned(), hashes as u32 + 2)));
    }
    let inner = repr.strip_prefix('"')?.strip_suffix('"')?;
    if inner.contains('\\') {
        return Some(Err("write Lean code in a raw string, `r#\"...\"#`, so that backslashes reach Lean as written".to_owned()));
    }
    Some(Ok((inner.to_owned(), 1)))
}

impl Leaf {
    fn new(span: Span, text: String) -> Leaf {
        Leaf { span, text, start: position(span.start()), end: position(span.end()) }
    }
}

fn collect(stream: impl IntoIterator<Item = TokenTree>, leaves: &mut Vec<Leaf>) {
    for token in stream {
        let TokenTree::Group(group) = &token else {
            let span = token.span();
            leaves.push(Leaf::new(span, span.source_text().unwrap_or_else(|| token.to_string())));
            continue;
        };
        let (open, close) = match group.delimiter() {
            Delimiter::Parenthesis => ("(", ")"),
            Delimiter::Brace => ("{", "}"),
            Delimiter::Bracket => ("[", "]"),
            Delimiter::None => ("", ""),
        };
        if !open.is_empty() {
            leaves.push(Leaf::new(group.span_open(), open.to_owned()));
        }
        collect(group.stream(), leaves);
        if !close.is_empty() {
            leaves.push(Leaf::new(group.span_close(), close.to_owned()));
        }
    }
}

/// The text between the delimiters of a macro invocation `path!{ ... }`, and the position
/// right after the opening delimiter. `start` is where the invocation begins.
fn invocation_contents(text: &str, start: (u32, u32)) -> Option<(&str, (u32, u32))> {
    let bang = text.find('!')?;
    let open = bang + 1 + text[bang + 1..].find(|c: char| !c.is_whitespace())?;
    let closing = match text[open..].chars().next()? {
        '{' => '}',
        '(' => ')',
        '[' => ']',
        _ => return None,
    };
    let content = text[open + 1..].trim_end().strip_suffix(closing)?;
    Some((content, advance(start, &text[..open + 1])))
}

fn from_tokens(tokens: Vec<TokenTree>) -> Result<Source, String> {
    let mut leaves = Vec::new();
    collect(tokens, &mut leaves);
    let call = Span::call_site();
    let file = file_of(call);
    let Some(first) = leaves.first() else {
        return Ok(Source::new("", position(call).0, 1, Spans::Tokens(leaves), file));
    };

    // The text of the invocation has everything, comments included. It is the text of this
    // block only if the block's first token is where that text says it is: inside another
    // macro's expansion the invocation is that macro's body and the tokens come from elsewhere.
    if let Some(text) = call.source_text() {
        if let Some((content, after_open)) = invocation_contents(&text, position(call.start())) {
            let leading = &content[..content.len() - content.trim_start().len()];
            if advance(after_open, leading) == first.start {
                return Ok(Source::new(content, after_open.0, after_open.1, Spans::Tokens(leaves), file));
            }
        }
    }

    // Otherwise lay the tokens out at their own positions. Comments are lost, layout is kept.
    let start = first.start;
    let mut at = start;
    let mut content = String::new();
    for leaf in &leaves {
        if leaf.start < at {
            return Err("cannot recover the source text of this `lean!` block; \
                        pass the code as a raw string instead: `lean!(r#\"...\"#)`"
                .to_owned());
        }
        while at.0 < leaf.start.0 {
            content.push('\n');
            at = (at.0 + 1, 1);
        }
        while at.1 < leaf.start.1 {
            content.push(' ');
            at.1 += 1;
        }
        content.push_str(&leaf.text);
        at = leaf.end;
    }
    Ok(Source::new(&content, start.0, start.1, Spans::Tokens(leaves), file))
}

/// The Lean file named by the macro's argument, and its absolute path.
pub fn from_file(input: TokenStream) -> Result<(Source, String), String> {
    let usage = "expected a path in a string literal: `lean_file!(\"src/proofs.lean\")`";
    let tokens: Vec<TokenTree> = input.into_iter().collect();
    let [TokenTree::Literal(literal)] = tokens.as_slice() else {
        return Err(usage.to_owned());
    };
    let (relative, _) = string_contents(&literal.to_string()).ok_or(usage)??;
    let root = std::env::var_os("CARGO_MANIFEST_DIR").ok_or("CARGO_MANIFEST_DIR is not set")?;
    let path = std::path::Path::new(&root).join(&relative);
    let text = std::fs::read_to_string(&path).map_err(|e| format!("cannot read {}: {e}", path.display()))?;
    let span = Literal::span(literal);
    let source = Source { text, spans: Spans::Whole(span), file: path.display().to_string(), first_line: 1, dedent: 0 };
    Ok((source, path.display().to_string()))
}
