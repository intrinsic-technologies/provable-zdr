//! zdr-relay: the parent instance's HTTP front end for the gate (README.md section 10).
//!
//! It runs on the untrusted parent and only moves public data (the attestation document) and
//! ciphertext. It never parses, logs or inspects request or reply bodies.

mod gate;
mod http;
mod stream;

use std::net::TcpStream;
use std::process::exit;
use std::time::Instant;

const USAGE: &str = "usage: zdr-relay gate HTTP_BIND WEIGHTS_STORE (--unix PATH | --cid CID) TERMINATOR [ARG ...]";

fn main() {
    // `gate` is the only command. gate::run reads its own arguments, after that word.
    if std::env::args().nth(1).as_deref() != Some("gate") {
        eprintln!("{USAGE}");
        exit(2);
    }
    if let Err(e) = gate::run() {
        eprintln!("zdr-relay gate: {e}");
        exit(1);
    }
}

/// Reads until the end of the head. Returns the head length and every byte read so far (the
/// head plus possibly the start of the body). Err(None): no head at all; Err(Some(s)): status s.
fn read_head(client: &mut TcpStream, deadline: Instant) -> Result<(usize, Vec<u8>), Option<u16>> {
    let mut buf = Vec::with_capacity(http::MAX_HEAD);
    let mut chunk = [0u8; 4096];
    loop {
        if let Some(end) = http::find_head_end(&buf).map_err(Some)? {
            return Ok((end, buf));
        }
        let want = (http::MAX_HEAD - buf.len()).min(chunk.len());
        match stream::read_some(client, &mut chunk[..want], deadline) {
            Ok(0) if buf.is_empty() => return Err(None),
            Ok(0) => return Err(Some(400)),
            Ok(n) => buf.extend_from_slice(&chunk[..n]),
            Err(e) if stream::is_timeout(&e) => return Err(Some(408)),
            Err(_) => return Err(None),
        }
    }
}
