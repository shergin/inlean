// The `lean` block of "Opaque types that a Rust function returns" in
// `docs/guide/foreign-types.md`, with the Rust type and functions it names and an export that
// reaches them.

#[derive(Clone, Debug, PartialEq)]
pub struct Token(String);

impl Token {
    pub fn parse(s: &str) -> Token {
        Token(s.trim().to_owned())
    }
    pub fn text(&self) -> String {
        self.0.clone()
    }
}

inlean::lean!(r#"
opaque TokenPointed : NonemptyType
def Token : Type := TokenPointed.type
instance : Nonempty Token := TokenPointed.property

@[extern "token_parse"] opaque Token.parse (s : @& String) : Token
@[extern "token_text"] opaque Token.text (t : @& Token) : String

@[export tokens]
def tokens (words : Array String) : Array Token := words.map Token.parse

@[export trimmed]
def trimmed (s : String) : String := (Token.parse s).text
"#);

fn main() {
    assert_eq!(tokens(vec![" a ".to_owned()]), [Token("a".to_owned())]);
    assert_eq!(trimmed(" b "), "b");
}
