//! A minimal JSON reader for the output of the Lean driver.

#[derive(Debug, Clone, PartialEq)]
pub enum Json {
    Null,
    Bool(bool),
    Num(f64),
    Str(String),
    Arr(Vec<Json>),
    Obj(Vec<(String, Json)>),
}

/// Nesting allowed in a document. The parser keeps its own stack, so this does not protect
/// the parser; it bounds what the recursive consumers of a document, and dropping it, need.
const MAX_DEPTH: usize = 4096;

impl Json {
    pub fn parse(text: &str) -> Result<Json, String> {
        let mut parser = Parser { bytes: text.as_bytes(), pos: 0 };
        let value = parser.value()?;
        parser.skip_whitespace();
        if parser.pos != parser.bytes.len() {
            return Err(parser.error("trailing characters"));
        }
        Ok(value)
    }

    pub fn get(&self, key: &str) -> Option<&Json> {
        match self {
            Json::Obj(fields) => fields.iter().find(|(k, _)| k == key).map(|(_, v)| v),
            _ => None,
        }
    }

    pub fn as_str(&self) -> Option<&str> {
        match self {
            Json::Str(s) => Some(s),
            _ => None,
        }
    }

    pub fn as_bool(&self) -> Option<bool> {
        match self {
            Json::Bool(b) => Some(*b),
            _ => None,
        }
    }

    pub fn as_arr(&self) -> Option<&[Json]> {
        match self {
            Json::Arr(items) => Some(items),
            _ => None,
        }
    }

    /// A non-negative integer that fits `u32`.
    pub fn as_u32(&self) -> Option<u32> {
        match self {
            Json::Num(n) if n.fract() == 0.0 && *n >= 0.0 && *n <= u32::MAX as f64 => Some(*n as u32),
            _ => None,
        }
    }

    pub fn is_null(&self) -> bool {
        matches!(self, Json::Null)
    }
}

struct Parser<'a> {
    bytes: &'a [u8],
    pos: usize,
}

/// An array or object whose closing bracket has not been read yet.
enum Open {
    Arr(Vec<Json>),
    /// The fields so far and the key of the field being read.
    Obj(Vec<(String, Json)>, String),
}

impl Parser<'_> {
    fn error(&self, what: &str) -> String {
        format!("invalid JSON at byte {}: {what}", self.pos)
    }

    fn skip_whitespace(&mut self) {
        while matches!(self.bytes.get(self.pos), Some(b' ' | b'\t' | b'\n' | b'\r')) {
            self.pos += 1;
        }
    }

    fn eat(&mut self, literal: &str) -> bool {
        if self.bytes[self.pos..].starts_with(literal.as_bytes()) {
            self.pos += literal.len();
            true
        } else {
            false
        }
    }

    /// Reads one value. Nesting is tracked on a heap stack, not by recursion, so a deeply
    /// nested document is an error, never a stack overflow.
    fn value(&mut self) -> Result<Json, String> {
        let mut open: Vec<Open> = Vec::new();
        loop {
            self.skip_whitespace();
            let mut value = match self.bytes.get(self.pos) {
                Some(b'{') | Some(b'[') if open.len() == MAX_DEPTH => return Err(self.error("nested too deeply")),
                Some(b'{') => {
                    self.pos += 1;
                    self.skip_whitespace();
                    if self.eat("}") {
                        Json::Obj(Vec::new())
                    } else {
                        let key = self.key()?;
                        open.push(Open::Obj(Vec::new(), key));
                        continue;
                    }
                }
                Some(b'[') => {
                    self.pos += 1;
                    self.skip_whitespace();
                    if self.eat("]") {
                        Json::Arr(Vec::new())
                    } else {
                        open.push(Open::Arr(Vec::new()));
                        continue;
                    }
                }
                Some(b'"') => Json::Str(self.string()?),
                Some(b't') if self.eat("true") => Json::Bool(true),
                Some(b'f') if self.eat("false") => Json::Bool(false),
                Some(b'n') if self.eat("null") => Json::Null,
                Some(b'-' | b'0'..=b'9') => self.number()?,
                _ => return Err(self.error("expected a value")),
            };
            // Put the value into its container, closing every container that ends here.
            loop {
                let Some(container) = open.last_mut() else {
                    return Ok(value);
                };
                self.skip_whitespace();
                match container {
                    Open::Arr(items) => {
                        items.push(value);
                        if self.eat(",") {
                            break;
                        }
                        if !self.eat("]") {
                            return Err(self.error("expected ',' or ']'"));
                        }
                    }
                    Open::Obj(fields, key) => {
                        fields.push((std::mem::take(key), value));
                        if self.eat(",") {
                            *key = self.key()?;
                            break;
                        }
                        if !self.eat("}") {
                            return Err(self.error("expected ',' or '}'"));
                        }
                    }
                }
                value = match open.pop() {
                    Some(Open::Arr(items)) => Json::Arr(items),
                    Some(Open::Obj(fields, _)) => Json::Obj(fields),
                    None => unreachable!("a container was just inspected"),
                };
            }
        }
    }

    /// Reads `"key":`.
    fn key(&mut self) -> Result<String, String> {
        self.skip_whitespace();
        let key = self.string()?;
        self.skip_whitespace();
        if !self.eat(":") {
            return Err(self.error("expected ':'"));
        }
        Ok(key)
    }

    fn number(&mut self) -> Result<Json, String> {
        let start = self.pos;
        while matches!(self.bytes.get(self.pos), Some(b'-' | b'+' | b'.' | b'e' | b'E' | b'0'..=b'9')) {
            self.pos += 1;
        }
        std::str::from_utf8(&self.bytes[start..self.pos])
            .ok()
            .and_then(|s| s.parse().ok())
            .map(Json::Num)
            .ok_or_else(|| self.error("invalid number"))
    }

    fn hex4(&mut self) -> Result<u32, String> {
        let digits = self.bytes.get(self.pos..self.pos + 4).ok_or_else(|| self.error("truncated \\u escape"))?;
        let value = std::str::from_utf8(digits)
            .ok()
            .and_then(|s| u32::from_str_radix(s, 16).ok())
            .ok_or_else(|| self.error("invalid \\u escape"))?;
        self.pos += 4;
        Ok(value)
    }

    fn string(&mut self) -> Result<String, String> {
        if !self.eat("\"") {
            return Err(self.error("expected a string"));
        }
        let mut out = String::new();
        loop {
            let start = self.pos;
            while !matches!(self.bytes.get(self.pos), None | Some(b'"' | b'\\')) {
                self.pos += 1;
            }
            // The input is a `&str` and the run stops only at ASCII bytes, so it is valid UTF-8.
            out.push_str(std::str::from_utf8(&self.bytes[start..self.pos]).map_err(|_| self.error("invalid UTF-8"))?);
            match self.bytes.get(self.pos) {
                None => return Err(self.error("unterminated string")),
                Some(b'"') => {
                    self.pos += 1;
                    return Ok(out);
                }
                Some(_) => {
                    self.pos += 1;
                    let escape = *self.bytes.get(self.pos).ok_or_else(|| self.error("unterminated escape"))?;
                    self.pos += 1;
                    match escape {
                        b'"' => out.push('"'),
                        b'\\' => out.push('\\'),
                        b'/' => out.push('/'),
                        b'b' => out.push('\u{8}'),
                        b'f' => out.push('\u{c}'),
                        b'n' => out.push('\n'),
                        b'r' => out.push('\r'),
                        b't' => out.push('\t'),
                        b'u' => {
                            let mut code = self.hex4()?;
                            if (0xD800..0xDC00).contains(&code) && self.eat("\\u") {
                                let low = self.hex4()?;
                                if !(0xDC00..0xE000).contains(&low) {
                                    return Err(self.error("unpaired surrogate"));
                                }
                                code = 0x10000 + ((code - 0xD800) << 10) + (low - 0xDC00);
                            }
                            out.push(char::from_u32(code).ok_or_else(|| self.error("invalid code point"))?);
                        }
                        _ => return Err(self.error("unknown escape")),
                    }
                }
            }
        }
    }
}
