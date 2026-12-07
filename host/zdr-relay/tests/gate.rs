//! The relay binary against an in-test gate on a Unix socket: the command line, every HTTP status,
//! and the exact ZG1 bytes on the gate's stream (README.md sections 1 and 10).
//!
//! A default build needs 6,829 chunks of 1 MiB for a LOAD. The tests that go past LOAD therefore need
//! the `test-hooks` build, where a weights store holds two small chunks.

use std::io::{BufRead, BufReader, Read, Write};
use std::net::{Shutdown, TcpStream};
use std::os::unix::net::UnixStream;
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdout, Command, Stdio};
use std::thread::{self, sleep};
use std::time::{Duration, Instant};

const BIN: &str = env!("CARGO_BIN_EXE_zdr-relay");
const USAGE: &str = "usage: zdr-relay gate HTTP_BIND WEIGHTS_STORE (--unix PATH | --cid CID) TERMINATOR [ARG ...]\n";
const WEIGHTS: &str = "0123456789abcdef0123456789ABCDEF";

// ---------------------------------------------------------------- the relay process and its gate

struct Relay {
    child: Child,
    stdout: BufReader<ChildStdout>,
    port: u16,
    /// The gate's end of the one stream.
    gate: UnixStream,
    dir: PathBuf,
}

impl Drop for Relay {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
        let _ = std::fs::remove_dir_all(&self.dir);
    }
}

/// A fresh directory for one test.
fn workdir(name: &str) -> PathBuf {
    // Under the system temp directory, not the target directory: a Unix socket path must stay
    // short however deep the checkout is.
    let dir = std::env::temp_dir().join(format!("zdr-relay-gate-{}-{name}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

/// Starts `zdr-relay gate` on a free port, with its weights store at `dir/store`, and connects as
/// the gate. TERMINATOR is `terminator(dir)`.
fn start(name: &str, terminator: fn(&Path) -> Vec<String>) -> Relay {
    let dir = workdir(name);
    let sock = dir.join("gate.sock");
    assert!(sock.as_os_str().len() < 100, "unix socket path too long: {sock:?}");
    let mut child = Command::new(BIN)
        .args(["gate", "127.0.0.1:0"])
        .arg(dir.join("store"))
        .arg("--unix")
        .arg(&sock)
        .args(terminator(&dir))
        .env_remove("ZDR_GATE_QEMU_TCG")
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let mut stdout = BufReader::new(child.stdout.take().unwrap());
    let mut line = String::new();
    stdout.read_line(&mut line).unwrap();
    let port = line
        .trim_end()
        .strip_prefix("zdr-relay listening on 127.0.0.1:")
        .unwrap_or_else(|| panic!("startup line {line:?}"))
        .parse()
        .unwrap();
    // The relay binds the gate's socket after it prints that line.
    let until = Instant::now() + Duration::from_secs(10);
    let gate = loop {
        match UnixStream::connect(&sock) {
            Ok(s) => break s,
            Err(_) if Instant::now() < until => sleep(Duration::from_millis(10)),
            Err(e) => panic!("gate socket {sock:?}: {e}"),
        }
    };
    gate.set_read_timeout(Some(Duration::from_secs(30))).unwrap();
    Relay {
        child,
        stdout,
        port,
        gate,
        dir,
    }
}

impl Relay {
    /// One HTTP request that the relay passes on. The gate must receive exactly `frames`, and
    /// answers with `reply` (which may be empty).
    fn exchange(&mut self, request: Vec<u8>, frames: &[u8], reply: &[u8]) -> Resp {
        let port = self.port;
        let client = thread::spawn(move || http(port, &request));
        let mut got = vec![0; frames.len()];
        self.gate.read_exact(&mut got).expect("the relay's frames");
        assert!(got == frames, "the gate received {:02x?}...", &got[..got.len().min(48)]);
        self.gate.write_all(reply).unwrap();
        client.join().unwrap()
    }

    /// What the gate still receives until the relay closes the stream.
    fn rest(&mut self) -> Vec<u8> {
        let mut rest = Vec::new();
        // A reset is the relay's shutdown of the stream, which also ends it. A timeout means the
        // relay left the stream open.
        match self.gate.read_to_end(&mut rest) {
            Ok(_) => {}
            Err(e) if e.kind() == std::io::ErrorKind::ConnectionReset => {}
            Err(e) => panic!("the relay did not close the gate stream: {e}"),
        }
        rest
    }

    /// Waits for the relay to exit. Returns its exit status and what it wrote to stderr.
    fn finish(&mut self) -> (Option<i32>, String) {
        let until = Instant::now() + Duration::from_secs(30);
        let status = loop {
            match self.child.try_wait().unwrap() {
                Some(status) => break status,
                None if Instant::now() < until => sleep(Duration::from_millis(10)),
                None => panic!("the relay did not exit"),
            }
        };
        let (mut out, mut err) = (String::new(), String::new());
        self.stdout.read_to_string(&mut out).unwrap();
        self.child.stderr.take().unwrap().read_to_string(&mut err).unwrap();
        assert_eq!(out, "", "the listening line is all the relay prints");
        (status.code(), err)
    }

    fn marker(&self) -> Option<String> {
        std::fs::read_to_string(self.dir.join("terminated")).ok()
    }
}

/// A termination command that succeeds at once.
fn succeeds(_: &Path) -> Vec<String> {
    vec!["true".into()]
}

/// A termination command that fails.
#[cfg(feature = "test-hooks")]
fn fails(_: &Path) -> Vec<String> {
    vec!["false".into()]
}

/// A termination command with arguments. It takes a moment, then records its last argument in
/// `dir/terminated`.
fn records(dir: &Path) -> Vec<String> {
    let script = r#"sleep 0.3; printf %s "$2" > "$1""#;
    let marker = dir.join("terminated").to_str().unwrap().to_owned();
    ["/bin/sh", "-c", script, "sh", marker.as_str(), "stopped"]
        .map(String::from)
        .to_vec()
}

fn frame(op: u8, body: &[u8]) -> Vec<u8> {
    let mut f = b"ZG1".to_vec();
    f.push(op);
    f.extend_from_slice(&(body.len() as u32).to_be_bytes());
    f.extend_from_slice(body);
    f
}

fn bytes(n: usize, step: usize) -> Vec<u8> {
    (0..n).map(|i| (i * step + 1) as u8).collect()
}

// ---------------------------------------------------------------- HTTP client

#[derive(Debug)]
struct Resp {
    status: u16,
    headers: Vec<(String, String)>,
    body: Vec<u8>,
}

impl Resp {
    fn header(&self, name: &str) -> Option<&str> {
        self.headers
            .iter()
            .find(|(n, _)| n.eq_ignore_ascii_case(name))
            .map(|(_, v)| v.as_str())
    }
}

/// Sends `request`, optionally half-closes, and reads to EOF. Checks what every response must
/// satisfy: Content-Length matches, `Connection: close`, then EOF.
fn http_raw(port: u16, request: &[u8], half_close: bool) -> Resp {
    let mut s = TcpStream::connect(("127.0.0.1", port)).unwrap();
    s.set_read_timeout(Some(Duration::from_secs(60))).unwrap();
    s.write_all(request).unwrap();
    if half_close {
        s.shutdown(Shutdown::Write).unwrap();
    }
    let mut raw = Vec::new();
    s.read_to_end(&mut raw).expect("the relay answers and closes");
    let end = raw
        .windows(4)
        .position(|w| w == b"\r\n\r\n")
        .expect("complete response head")
        + 4;
    let head = std::str::from_utf8(&raw[..end - 4]).unwrap();
    let mut lines = head.split("\r\n");
    let status_line = lines.next().unwrap();
    assert!(status_line.starts_with("HTTP/1.1 "), "{status_line}");
    let status = status_line[9..12].parse().unwrap();
    let headers: Vec<(String, String)> = lines
        .map(|l| l.split_once(": ").unwrap())
        .map(|(n, v)| (n.to_string(), v.to_string()))
        .collect();
    let r = Resp {
        status,
        headers,
        body: raw[end..].to_vec(),
    };
    assert_eq!(
        r.header("content-length"),
        Some(r.body.len().to_string().as_str()),
        "{r:?}"
    );
    assert_eq!(r.header("connection"), Some("close"));
    r
}

fn http(port: u16, request: &[u8]) -> Resp {
    http_raw(port, request, false)
}

/// A POST with a correct Content-Length, then `headers`.
fn post(path: &str, headers: &[(&str, &str)], body: &[u8]) -> Vec<u8> {
    let mut head = format!("POST {path} HTTP/1.1\r\nContent-Length: {}\r\n", body.len());
    for (name, value) in headers {
        head += &format!("{name}: {value}\r\n");
    }
    let mut request = (head + "\r\n").into_bytes();
    request.extend_from_slice(body);
    request
}

/// A request written out by hand: `head` lines, a blank line, then `body`.
fn raw(head: &str, body: &[u8]) -> Vec<u8> {
    let mut request = format!("{head}\r\n\r\n").into_bytes();
    request.extend_from_slice(body);
    request
}

fn session() -> Vec<u8> {
    post("/v3/session", &[], &bytes(32, 1))
}

fn load() -> Vec<u8> {
    post("/v3/load", &[("X-Weights-Id", WEIGHTS)], &bytes(97, 3))
}

fn req() -> Vec<u8> {
    post("/v3/req", &[], &bytes(1048, 5))
}

fn end() -> Vec<u8> {
    post("/v3/end", &[], &bytes(27, 7))
}

/// The relay answers each request with `status` and an empty body, and sends the gate nothing: the
/// next exchange finds its own frame first on the stream.
fn rejected(r: &Relay, status: u16, requests: &[Vec<u8>]) {
    for request in requests {
        let resp = http(r.port, request);
        let shown = String::from_utf8_lossy(&request[..request.len().min(80)]);
        assert_eq!(resp.status, status, "{shown:?}");
        assert!(resp.body.is_empty(), "{shown:?}");
    }
}

// ---------------------------------------------------------------- the command line

#[test]
fn gate_is_the_only_command() {
    let old: [&[&str]; 7] = [
        &[],
        &["unlock"],
        &["unlock", "envelope", "out", "--cid", "16"],
        &["--listen", "127.0.0.1:0", "--enclave", "unix:/nonexistent"],
        &["--help"],
        &["Gate"],
        &["127.0.0.1:0", "store", "--unix", "sock", "true"],
    ];
    for args in old {
        let out = Command::new(BIN).args(args).stdin(Stdio::null()).output().unwrap();
        assert_eq!(out.status.code(), Some(2), "{args:?}");
        assert_eq!(String::from_utf8(out.stderr).unwrap(), USAGE, "{args:?}");
        assert!(out.stdout.is_empty(), "{args:?}");
    }
}

#[test]
fn gate_arguments() {
    let usage = "usage: gate HTTP_BIND WEIGHTS_STORE (--unix PATH | --cid CID) TERMINATOR [ARG ...]";
    let cases: [(&[&str], &str); 4] = [
        (&["gate"], usage),
        (&["gate", "127.0.0.1:0", "store", "--unix"], usage),
        (
            &["gate", "127.0.0.1:0", "store", "--unix", "sock"],
            "missing enclave termination command",
        ),
        (
            &["gate", "127.0.0.1:0", "store", "--tcp", "127.0.0.1:1", "true"],
            "expected --unix or --cid",
        ),
    ];
    for (args, message) in cases {
        let out = Command::new(BIN).args(args).stdin(Stdio::null()).output().unwrap();
        assert_eq!(out.status.code(), Some(1), "{args:?}");
        assert_eq!(
            String::from_utf8(out.stderr).unwrap(),
            format!("zdr-relay gate: {message}\n")
        );
        assert!(out.stdout.is_empty(), "{args:?}");
    }
}

// ---------------------------------------------------------------- one session

#[test]
fn rejections_send_the_gate_nothing_and_a_session_is_relayed() {
    let mut r = start("session", succeeds);
    let nonce = bytes(32, 1);
    let line = "POST /v3/session HTTP/1.1";

    // Not one of the four request lines.
    rejected(
        &r,
        404,
        &[
            raw("GET /v3/session HTTP/1.1", b""),
            raw("POST /v3/session HTTP/1.0\r\nContent-Length: 32", &nonce),
            raw("POST /v3/session/ HTTP/1.1\r\nContent-Length: 32", &nonce),
            raw("post /v3/session HTTP/1.1\r\nContent-Length: 32", &nonce),
            raw("POST /v3/unlock HTTP/1.1\r\nContent-Length: 0", b""),
            raw("POST /v1/attest HTTP/1.1\r\nContent-Length: 32", &nonce),
            raw("POST /v1/infer HTTP/1.1\r\nContent-Length: 0", b""),
            raw("GET /healthz HTTP/1.1", b""),
        ],
    );
    // One of them, with a head or a length the relay does not accept.
    rejected(
        &r,
        400,
        &[
            raw(line, &nonce),
            raw(&format!("{line}\r\nContent-Length: 31"), &nonce[..31]),
            raw(&format!("{line}\r\nContent-Length: 33"), &bytes(33, 1)),
            raw(&format!("{line}\r\nContent-Length: 32"), &bytes(33, 1)),
            raw(&format!("{line}\r\nContent-Length: 0x20"), &nonce),
            raw(&format!("{line}\r\nContent-Length: 32\r\nContent-Length: 32"), &nonce),
            raw(
                &format!("{line}\r\nContent-Length: 32\r\nTransfer-Encoding: chunked"),
                &nonce,
            ),
            raw(&format!("{line}\r\nContent-Length: 32\r\nno colon"), &nonce),
            post("/v3/session", &[("X-Weights-Id", WEIGHTS)], &nonce),
            post("/v3/load", &[], &bytes(97, 3)),
            post("/v3/load", &[("X-Weights-Id", &WEIGHTS[1..])], &bytes(97, 3)),
            post(
                "/v3/load",
                &[("X-Weights-Id", "0123456789abcdef0123456789abcdeg")],
                &bytes(97, 3),
            ),
            post(
                "/v3/load",
                &[("X-Weights-Id", WEIGHTS), ("x-weights-id", WEIGHTS)],
                &bytes(97, 3),
            ),
            post("/v3/req", &[], &bytes(1047, 5)),
            post("/v3/end", &[], &bytes(28, 7)),
        ],
    );
    // A body that ends early, and a head that never ends.
    let short = http_raw(
        r.port,
        &raw(&format!("{line}\r\nContent-Length: 32"), &nonce[..10]),
        true,
    );
    assert_eq!(short.status, 400);
    let mut long = format!("{line}\r\nX: ").into_bytes();
    long.resize(8192, b'a');
    assert_eq!(http(r.port, &long).status, 431);
    // A client that half-closes without sending a byte gets 400, and the relay goes on.
    assert_eq!(http_raw(r.port, b"", true).status, 400);
    // So does a client that disconnects at once; no answer can reach it.
    drop(TcpStream::connect(("127.0.0.1", r.port)).unwrap());
    // Well formed, but only a session can come first.
    rejected(&r, 409, &[load(), req(), end()]);

    let doc = bytes(4500, 11);
    let resp = r.exchange(session(), &frame(1, &nonce), &frame(0x81, &doc));
    assert_eq!(resp.status, 200);
    assert_eq!(resp.header("content-type"), Some("application/octet-stream"));
    assert!(resp.body == doc);

    // After the session only a load is in order.
    rejected(&r, 409, &[session(), req(), end()]);
    // The store has no such weights: the relay sends LOAD, then closes the stream and answers 502.
    // That ends the session: it runs the termination command and exits with status 1.
    let resp = r.exchange(load(), &frame(4, &bytes(97, 3)), b"");
    assert_eq!(resp.status, 502);
    assert!(resp.body.is_empty());
    assert_eq!(r.rest(), b"");
    let (code, stderr) = r.finish();
    assert_eq!(code, Some(1));
    assert!(
        stderr.starts_with("zdr-relay gate: ") && stderr.ends_with('\n'),
        "{stderr:?}"
    );
}

#[test]
fn fail_keeps_the_session_and_an_invalid_reply_ends_it() {
    let mut r = start("fail", records);
    let attest = frame(1, &bytes(32, 1));
    // FAIL: 502, and the session is where it was.
    for _ in 0..2 {
        let resp = r.exchange(session(), &attest, &frame(0x84, b""));
        assert_eq!(resp.status, 502);
        assert!(resp.body.is_empty());
    }
    // The largest DOC.
    let doc = bytes(12288, 13);
    let resp = r.exchange(session(), &attest, &frame(0x81, &doc));
    assert_eq!(resp.status, 200);
    assert!(resp.body == doc);
    assert_eq!(r.marker(), None);
    drop(r);

    // Anything else than a DOC or a FAIL: 502, the termination command, exit status 1.
    let invalid: [Vec<u8>; 8] = [
        frame(0x81, b""),
        b"ZG1\x81\x00\x00\x30\x01".to_vec(),
        frame(0x85, &[0; 21]),
        frame(0x82, &[0; 5]),
        frame(0x01, &bytes(32, 1)),
        b"ZG1\x84\x00\x00\x00\x01".to_vec(),
        b"ZG2\x81\x00\x00\x00\x01x".to_vec(),
        b"zg1\x84\x00\x00\x00\x00".to_vec(),
    ];
    for (i, reply) in invalid.iter().enumerate() {
        let mut r = start(&format!("invalid-{i}"), records);
        let resp = r.exchange(session(), &attest, reply);
        assert_eq!(resp.status, 502, "case {i}");
        assert!(resp.body.is_empty(), "case {i}");
        assert_eq!(r.rest(), b"", "case {i}");
        let (code, stderr) = r.finish();
        assert_eq!(
            (code, stderr.as_str()),
            (Some(1), "zdr-relay gate: invalid gate reply\n"),
            "case {i}"
        );
        assert_eq!(r.marker().as_deref(), Some("stopped"), "case {i}");
    }

    // The gate closes its stream instead of answering.
    let mut r = start("closed", records);
    let port = r.port;
    let client = thread::spawn(move || http(port, &session()));
    let mut got = vec![0; attest.len()];
    r.gate.read_exact(&mut got).unwrap();
    assert!(got == attest);
    r.gate.shutdown(Shutdown::Both).unwrap();
    assert_eq!(client.join().unwrap().status, 502);
    let (code, stderr) = r.finish();
    assert_eq!(code, Some(1));
    assert!(stderr.starts_with("zdr-relay gate: "), "{stderr:?}");
    assert_eq!(r.marker().as_deref(), Some("stopped"));
}

// ---------------------------------------------------------------- past LOAD (test-hooks sizes)

/// Writes the two chunk files of a `test-hooks` store and returns their contents.
#[cfg(feature = "test-hooks")]
fn store(r: &Relay, sizes: [usize; 2]) -> [Vec<u8>; 2] {
    let dir = r.dir.join("store").join(WEIGHTS);
    std::fs::create_dir_all(&dir).unwrap();
    let chunks = [bytes(sizes[0], 17), bytes(sizes[1], 19)];
    for (j, chunk) in chunks.iter().enumerate() {
        std::fs::write(dir.join(format!("{j:04}")), chunk).unwrap();
    }
    chunks
}

/// Session and load, up to the gate's READY.
#[cfg(feature = "test-hooks")]
fn loaded(name: &str, terminator: fn(&Path) -> Vec<String>) -> Relay {
    let mut r = start(name, terminator);
    let [first, second] = store(&r, [528, 272]);
    let resp = r.exchange(session(), &frame(1, &bytes(32, 1)), &frame(0x81, b"doc"));
    assert_eq!(resp.status, 200);
    // LOAD, then every chunk of the store as one WEIGHTS frame, in order.
    let frames = [frame(4, &bytes(97, 3)), frame(3, &first), frame(3, &second)].concat();
    let ready = bytes(21, 23);
    let resp = r.exchange(load(), &frames, &frame(0x85, &ready));
    assert_eq!(resp.status, 200);
    assert_eq!(resp.header("content-type"), Some("application/octet-stream"));
    assert!(resp.body == ready);
    r
}

#[cfg(feature = "test-hooks")]
#[test]
fn whole_session() {
    let mut r = loaded("whole", records);
    // After READY: requests, then one end.
    rejected(&r, 409, &[session(), load()]);
    let request = frame(2, &bytes(1048, 5));
    let reply = bytes(13881, 29);
    let resp = r.exchange(req(), &request, &frame(0x82, &reply));
    assert_eq!(resp.status, 200);
    assert_eq!(resp.header("content-type"), Some("application/octet-stream"));
    assert!(resp.body == reply);
    // FAIL to a request: 502, and the next request is still served.
    let resp = r.exchange(req(), &request, &frame(0x84, b""));
    assert_eq!(resp.status, 502);
    assert!(resp.body.is_empty());
    let resp = r.exchange(req(), &request, &frame(0x82, &reply));
    assert_eq!(resp.status, 200);
    assert!(resp.body == reply);
    rejected(&r, 409, &[session(), load()]);

    // END has no reply frame. The relay answers once the termination command has finished.
    assert_eq!(r.marker(), None);
    let resp = r.exchange(end(), &frame(6, &bytes(27, 7)), b"");
    assert_eq!(resp.status, 200);
    assert!(resp.body.is_empty());
    assert_eq!(r.marker().as_deref(), Some("stopped"));
    assert_eq!(r.rest(), b"");
    assert_eq!(r.finish(), (Some(0), String::new()));
}

#[cfg(feature = "test-hooks")]
#[test]
fn end_reports_a_failed_termination() {
    let mut r = loaded("end-fails", fails);
    let resp = r.exchange(end(), &frame(6, &bytes(27, 7)), b"");
    assert_eq!(resp.status, 502);
    assert!(resp.body.is_empty());
    assert_eq!(
        r.finish(),
        (Some(1), "zdr-relay gate: enclave termination failed\n".to_owned())
    );
}

#[cfg(feature = "test-hooks")]
#[test]
fn a_reply_of_the_wrong_length_to_a_request_ends_the_session() {
    let mut r = loaded("req-invalid", records);
    // A reply frame one byte short of §5.3's size.
    let resp = r.exchange(req(), &frame(2, &bytes(1048, 5)), &frame(0x82, &bytes(13880, 29)));
    assert_eq!(resp.status, 502);
    assert_eq!(r.finish(), (Some(1), "zdr-relay gate: invalid gate reply\n".to_owned()));
    assert_eq!(r.marker().as_deref(), Some("stopped"));
}

#[cfg(feature = "test-hooks")]
#[test]
fn a_refused_load_ends_the_session() {
    // The gate answers LOAD with FAIL: 502, the termination command, exit status 0.
    let mut r = start("load-fail", records);
    store(&r, [528, 272]);
    let resp = r.exchange(session(), &frame(1, &bytes(32, 1)), &frame(0x81, b"doc"));
    assert_eq!(resp.status, 200);
    let resp = r.exchange(load(), &frame(4, &bytes(97, 3)), &frame(0x84, b""));
    assert_eq!(resp.status, 502);
    assert!(resp.body.is_empty());
    assert_eq!(r.finish(), (Some(0), String::new()));
    assert_eq!(r.marker().as_deref(), Some("stopped"));

    // A chunk file of the wrong size: the relay sends LOAD and the chunks before it, then closes
    // the stream. 502, the termination command, exit status 1.
    let mut r = start("load-size", records);
    let [first, _] = store(&r, [528, 271]);
    let resp = r.exchange(session(), &frame(1, &bytes(32, 1)), &frame(0x81, b"doc"));
    assert_eq!(resp.status, 200);
    let frames = [frame(4, &bytes(97, 3)), frame(3, &first)].concat();
    let resp = r.exchange(load(), &frames, b"");
    assert_eq!(resp.status, 502);
    assert_eq!(r.rest(), b"");
    let (code, stderr) = r.finish();
    assert_eq!(code, Some(1));
    assert!(stderr.starts_with("zdr-relay gate: "), "{stderr:?}");
    assert_eq!(r.marker().as_deref(), Some("stopped"));
}
