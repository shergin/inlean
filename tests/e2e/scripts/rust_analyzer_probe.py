# Opens a crate in rust-analyzer over LSP, as an editor does, and prints what it shows for the
# inlean blocks of one file: the expansion of each `lean!` and `lean_file!` call, the hover on
# the first call of each exported function, and the file's diagnostics. With --fake-lean it
# also prints every start of Lean. --edit changes the open buffer and prints all of it again.
#
# A manual check, not run by CI. It answers: does the macro server get
# RUST_ANALYZER_INTERNALS_DO_NOT_USE, does it ever start Lean, and does each form resolve from
# the cache once `cargo check` has compiled the block.
#
# Needs: a rust-analyzer binary; a crate whose src/main.rs (or --file) uses the macros; a cache
# directory in INLEAN_CACHE_DIR, empty or filled by `cargo check` with the same variable.
# --fake-lean DIR writes DIR/bin/lean, which answers `--version` as the pinned release, logs
# every start to DIR/starts.log and fails otherwise; it is what rust-analyzer gets as
# INLEAN_LEAN_TOOLCHAIN, with INLEAN_OFFLINE=1. Python's standard library only.
#
#   export INLEAN_CACHE_DIR=/tmp/ra-cache
#   python3 tests/e2e/scripts/rust_analyzer_probe.py "$(rustup which rust-analyzer)" CRATE \
#       --fake-lean /tmp/fake-lean                  # nothing cached: nothing resolves, no Lean
#   (cd CRATE && cargo check)                       # runs the real Lean, fills the cache
#   python3 tests/e2e/scripts/rust_analyzer_probe.py "$(rustup which rust-analyzer)" CRATE \
#       --fake-lean /tmp/fake-lean --edit 'x + x' 'x + x + 1'
#
# rust-analyzer uses the macro server of the crate's toolchain, so the crate's toolchain must
# be the one rust-analyzer belongs to (a rust-toolchain.toml in the crate pins it).
import argparse, json, os, queue, re, subprocess, sys, threading, time

p = argparse.ArgumentParser()
p.add_argument("rust_analyzer")
p.add_argument("crate")
p.add_argument("--file", default="src/main.rs")
p.add_argument("--fake-lean", metavar="DIR")
p.add_argument("--edit", nargs=2, metavar=("OLD", "NEW"))
args = p.parse_args()
if "INLEAN_CACHE_DIR" not in os.environ:
    sys.exit("set INLEAN_CACHE_DIR")
crate = os.path.abspath(args.crate)
path = os.path.join(crate, args.file)
uri = "file://" + path
text = open(path).read()
env = dict(os.environ)

if args.fake_lean:
    root = os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))
    toolchain_rs = open(os.path.join(root, "crates/inlean-codegen/src/toolchain.rs")).read()
    version = re.search(r'LEAN_VERSION: &str = "([^"]+)"', toolchain_rs).group(1)
    fake = os.path.abspath(args.fake_lean)
    log = os.path.join(fake, "starts.log")
    os.makedirs(os.path.join(fake, "bin"), exist_ok=True)
    with open(os.path.join(fake, "bin", "lean"), "w") as f:
        f.write(f"""#!/bin/sh
echo "parent=$(ps -o comm= -p $PPID) RUST_ANALYZER_INTERNALS_DO_NOT_USE=${{RUST_ANALYZER_INTERNALS_DO_NOT_USE-unset}} $*" >> {log}
[ "$1" = --version ] && echo "Lean (version {version}, fake)" && exit 0
exit 1
""")
    os.chmod(os.path.join(fake, "bin", "lean"), 0o755)
    if os.path.exists(log):
        os.remove(log)
    env.update(INLEAN_LEAN_TOOLCHAIN=fake, INLEAN_OFFLINE="1")

ra = subprocess.Popen([args.rust_analyzer], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                      stderr=subprocess.DEVNULL, cwd=crate, env=env)
inbox, replies, status = queue.Queue(), {}, [None]
config = {"checkOnSave": False, "diagnostics": {"experimental": {"enable": True}}}

def read():
    while True:
        length = None
        while (line := ra.stdout.readline().strip()):
            if line.lower().startswith(b"content-length:"):
                length = int(line.split(b":")[1])
        if length is None:
            return
        inbox.put(json.loads(ra.stdout.read(length)))

threading.Thread(target=read, daemon=True).start()

def send(**message):
    data = json.dumps({"jsonrpc": "2.0", **message}).encode()
    ra.stdin.write(b"Content-Length: %d\r\n\r\n%s" % (len(data), data))
    ra.stdin.flush()

def pump(seconds):
    end = time.time() + seconds
    while time.time() < end:
        try:
            m = inbox.get(timeout=0.1)
        except queue.Empty:
            continue
        if "id" in m and "method" in m:  # a request from the server
            items = m["params"].get("items", []) if m["method"] == "workspace/configuration" else None
            send(id=m["id"], result=[config for _ in items] if items is not None else None)
        elif m.get("method") == "experimental/serverStatus":
            status[0] = m["params"]
        elif "id" in m:
            replies[m["id"]] = m

def request(method, params):
    request.n = getattr(request, "n", 0) + 1
    send(id=request.n, method=method, params=params)
    end = time.time() + 120
    while request.n not in replies and time.time() < end:
        pump(0.1)
    return replies.pop(request.n, {}).get("result")

def wait_until_quiet():
    end = time.time() + 600
    while not (status[0] or {}).get("quiescent") and time.time() < end:
        pump(0.2)
    pump(2)

def position(offset):
    return {"line": text.count("\n", 0, offset), "character": offset - text.rfind("\n", 0, offset) - 1}

def report():
    for m in re.finditer(r"\b(lean|lean_file)!\s*[({]", text):
        result = request("rust-analyzer/expandMacro", {"textDocument": {"uri": uri}, "position": position(m.start())})
        expansion = (result or {}).get("expansion", "")
        fns = re.findall(r"pub fn (\w+)", expansion)
        print(f"  line {position(m.start())['line'] + 1} {m.group(1)}!: {len(expansion)} chars, fns {fns}")
    sources = text + "".join(open(os.path.join(crate, f)).read() for f in re.findall(r'lean_file!\s*\(\s*"([^"]+)"', text))
    for name in dict.fromkeys(re.findall(r"@\[export (\w+)\]", sources)):
        call = re.search(rf"\b{name}\(", text)
        if call:
            hover = request("textDocument/hover", {"textDocument": {"uri": uri}, "position": position(call.start())})
            shown = re.search(r"fn [^\n`]*", hover["contents"]["value"]).group(0) if hover else None
            print(f"  hover {name}: {shown}")
    result = request("textDocument/diagnostic", {"textDocument": {"uri": uri}}) or {}
    for d in result.get("items", []):
        print(f"  diagnostic line {d['range']['start']['line'] + 1} [{d.get('code')}] {d['message'].splitlines()[0]}")
    print(f"  {len(result.get('items', []))} diagnostics")

server = request("initialize", {"processId": os.getpid(), "rootUri": "file://" + crate,
                                "capabilities": {"experimental": {"serverStatusNotification": True},
                                                 "workspace": {"configuration": True}},
                                "initializationOptions": config})["serverInfo"]
print(f"{server['name']} {server['version']}")
send(method="initialized", params={})
send(method="textDocument/didOpen", params={"textDocument": {"uri": uri, "languageId": "rust", "version": 1, "text": text}})
wait_until_quiet()

ps = subprocess.run(["ps", "-A", "-o", "pid=,ppid=,command="], capture_output=True, text=True).stdout.splitlines()
for pid, ppid, command in (line.split(None, 2) for line in ps):
    if int(ppid) == ra.pid:
        environment = subprocess.run(["ps", "eww", "-o", "command=", "-p", pid], capture_output=True, text=True).stdout
        marked = "RUST_ANALYZER_INTERNALS_DO_NOT_USE=" in environment
        print(f"macro server {command}: RUST_ANALYZER_INTERNALS_DO_NOT_USE {'set' if marked else 'not set'}")
report()

if args.edit:
    old, new = args.edit
    if old not in text:
        sys.exit(f"{old!r} is not in {args.file}")
    text = text.replace(old, new, 1)
    send(method="textDocument/didChange", params={"textDocument": {"uri": uri, "version": 2}, "contentChanges": [{"text": text}]})
    wait_until_quiet()
    print(f"after editing {old!r} to {new!r}:")
    report()

request("shutdown", None)
send(method="exit")
ra.wait(10)
if args.fake_lean:
    starts = open(log).read().splitlines() if os.path.exists(log) else []
    print(f"Lean started {len(starts)} times")
    for line in starts:
        print("  " + line)
