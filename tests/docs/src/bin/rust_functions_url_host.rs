// The `lean` block of "Models and trust" in `docs/guide/rust-functions.md`, with the opaque type
// it takes, the Rust function it names, and an export that reaches it.

#[derive(Clone, Debug, PartialEq)]
pub struct Url(String);

impl Url {
    pub fn host(&self) -> String {
        self.0.split("://").nth(1).unwrap_or("").split('/').next().unwrap_or("").to_owned()
    }
}

inlean::lean!(r#"
opaque Url : Type

@[extern "url_host"] opaque Url.host (u : @& Url) : String

@[export host]
def host (u : Url) : String := u.host
"#);

fn main() {
    assert_eq!(host(Url("https://a.example/path".into())), "a.example");
}
