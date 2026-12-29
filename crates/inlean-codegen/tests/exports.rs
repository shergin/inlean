//! `@[export]` on a declaration that Lean compiles no code for, through `inlean_codegen::expand`
//! with real Lean: no Rust function can come of one, so the block is rejected with the reason
//! rather than built without the export.

use inlean_codegen::{expand, Failure, Options};

mod support;

const RT: &str = "::inlean_runtime";

/// The generated code for `snippet`, which must be accepted.
fn code(snippet: &str) -> String {
    match expand(snippet, "m", RT, &Options::default()) {
        Ok(expansion) => expansion.code,
        Err(Failure::Rejected(diagnostics)) => panic!("rejected: {diagnostics:#?}"),
        Err(Failure::Unavailable(e)) => panic!("Lean is not available: {e}"),
    }
}

/// Checks that the messages for `snippet` are exactly `expected`, from the first line to the
/// last, each with the text of the snippet from where it is reported to the end of that line.
fn rejected(snippet: &str, expected: &[(&str, &str)]) {
    match expand(snippet, "m", RT, &Options::default()) {
        Ok(expansion) => panic!("accepted:\n{snippet}\n---\n{}", expansion.code),
        Err(Failure::Rejected(diagnostics)) => {
            let at = |line: u32, col: u32| -> String {
                snippet.lines().nth(line as usize - 1).unwrap().chars().skip(col as usize).collect()
            };
            // Lean lists the declarations of a block in an order of its own.
            let mut diagnostics: Vec<_> = diagnostics.iter().collect();
            diagnostics.sort_by_key(|d| (d.line, d.col));
            let found: Vec<_> = diagnostics.iter().map(|d| (at(d.line, d.col), d.message.as_str())).collect();
            let expected: Vec<_> = expected.iter().map(|(at, message)| (at.to_string(), *message)).collect();
            assert_eq!(found, expected, "{snippet}");
        }
        Err(Failure::Unavailable(e)) => panic!("Lean is not available: {e}"),
    }
}

fn returns_a_type(name: &str) -> String {
    format!(
        "`{name}` is marked `@[export]`, but it returns a type, which Lean compiles no code for: an exported function \
         must return a value, not a type"
    )
}

fn is_a_type(name: &str) -> String {
    format!(
        "`{name}` is marked `@[export]`, but it is a type, which Lean compiles no code for: `@[export]` is for \
         functions, and a type of the block gets its Rust definition from the exported functions that mention it"
    )
}

/// Every declaration of a block is reported, each at its own name.
#[test]
fn a_function_that_returns_a_type() {
    let snippet = "@[export k] def k (_n : UInt8) : Type := Nat\n\
                   @[export k_constant] def K : Type := Nat\n\
                   @[export k_abbrev]\nabbrev Short := Nat\n\
                   @[export k_param] def param (α : Type) : Type := List α";
    rejected(
        snippet,
        &[
            ("k (_n : UInt8) : Type := Nat", &returns_a_type("k")),
            ("K : Type := Nat", &returns_a_type("K")),
            ("Short := Nat", &returns_a_type("Short")),
            ("param (α : Type) : Type := List α", &returns_a_type("param")),
        ],
    );
}

#[test]
fn a_function_that_returns_a_proposition() {
    rejected(
        "@[export p] def p (n : Nat) : Prop := n < 10",
        &[(
            "p (n : Nat) : Prop := n < 10",
            "`p` is marked `@[export]`, but it returns a proposition, which Lean compiles no code for: an exported \
             function must return a value, such as a `Bool`",
        )],
    );
}

#[test]
fn a_type() {
    rejected(
        "@[export s] structure S where\n  n : Nat\n@[export i] inductive I | a | b",
        &[("S where", &is_a_type("S")), ("I | a | b", &is_a_type("I"))],
    );
}

#[test]
fn a_theorem() {
    rejected(
        "@[export t] theorem t : 1 + 1 = 2 := rfl",
        &[(
            "t : 1 + 1 = 2 := rfl",
            "`t` is marked `@[export]`, but it is a proof, which Lean compiles no code for: there is nothing for Rust to \
             call, and a theorem is checked without `@[export]`",
        )],
    );
}

#[test]
fn a_noncomputable_function() {
    rejected(
        "@[export k] noncomputable def k (n : Nat) : Nat := Classical.choice ⟨n⟩",
        &[(
            "k (n : Nat) : Nat := Classical.choice ⟨n⟩",
            "`k` is marked `@[export]`, but it is `noncomputable`: Lean compiled no code for it, so there is nothing for \
             Rust to call",
        )],
    );
}

/// Where the reason has no name, the message still says that there is no code.
#[test]
fn a_function_that_is_only_inlined() {
    rejected(
        "@[export k, macro_inline] def k (n : UInt8) : UInt8 := n",
        &[(
            "k (n : UInt8) : UInt8 := n",
            "`k` is marked `@[export]`, but Lean compiled no code for it, so there is nothing for Rust to call",
        )],
    );
}

/// An export that is fine does not save the block: it would be built without the other one.
#[test]
fn next_to_a_function_that_has_code() {
    rejected(
        "@[export k] def k (_n : UInt8) : Type := Nat\n@[export j] def j (n : UInt8) : UInt8 := n",
        &[("k (_n : UInt8) : Type := Nat", &returns_a_type("k"))],
    );
}

/// A function that is `@[implemented_by]` has no code of its own either, and is reported once,
/// for what is wrong with it.
#[test]
fn implemented_by_is_reported_once() {
    rejected(
        "def other (n : UInt8) : UInt8 := n\n@[export k, implemented_by other] def k (n : UInt8) : UInt8 := n",
        &[(
            "k (n : UInt8) : UInt8 := n",
            "`k` is `@[implemented_by other]`: what would run is not what the proofs are about",
        )],
    );
}

/// Lean compiles a `partial` function under its own name, though the logic sees only an opaque
/// constant. The types and proofs next to it need no code as long as they are not exported.
#[test]
fn a_partial_function_has_code() {
    let code = code(
        "@[export k] partial def k (n : Nat) : Nat := if n == 0 then 0 else k (n - 1)\n\
         def K : Type := Nat\n\
         theorem t : 1 + 1 = 2 := rfl",
    );
    support::run(&code, "assert_eq!(k(5u8), 0u8.into());");
}
