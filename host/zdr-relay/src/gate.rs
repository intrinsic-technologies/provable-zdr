//! One process owns a gate's outbound stream, serializing all HTTP operations on it.
use super::{http, read_head, stream};
use std::fs::File;
use std::io::{self, Read, Write};
use std::net::{TcpListener, TcpStream};
use std::os::unix::net::UnixListener;
use std::path::Path;
use std::process::Command;
use std::time::{Duration, Instant};

const HOOKS: bool = cfg!(feature = "test-hooks");
const CHUNKS: usize = if HOOKS { 2 } else { 6829 };
const MIB: usize = 1048576;
const LIMIT: Duration = Duration::from_secs(530);

struct Request {
    op: u8,
    weights: Option<String>,
    body: Vec<u8>,
}

fn request(client: &mut TcpStream) -> Result<Request, u16> {
    let deadline = Instant::now() + Duration::from_secs(30);
    let (end, buf) = read_head(client, deadline).map_err(|s| s.unwrap_or(400))?;
    let mut lines = std::str::from_utf8(&buf[..end]).map_err(|_| 400u16)?.split("\r\n");
    let (op, size) = match lines.next() {
        Some("POST /v3/session HTTP/1.1") => (1, 32),
        Some("POST /v3/load HTTP/1.1") => (4, 97),
        Some("POST /v3/req HTTP/1.1") => (2, 1048),
        Some("POST /v3/end HTTP/1.1") => (6, 27),
        _ => return Err(404),
    };
    let mut len = None;
    let mut weights = None;
    for line in lines.take_while(|l| !l.is_empty()) {
        let (k, v) = line.split_once(':').ok_or(400u16)?;
        let v = v.trim();
        match k.to_ascii_lowercase().as_str() {
            "content-length" if len.is_none() => len = Some(v.parse::<usize>().map_err(|_| 400u16)?),
            "x-weights-id" if weights.is_none() && v.len() == 32 && v.bytes().all(|b| b.is_ascii_hexdigit()) => {
                weights = Some(v.to_owned())
            }
            "transfer-encoding" | "content-length" | "x-weights-id" => return Err(400),
            _ => (),
        }
    }
    if len != Some(size) || (op == 4) != weights.is_some() || buf.len() - end > size {
        return Err(400);
    }
    let mut body = buf[end..].to_vec();
    let have = body.len();
    body.resize(size, 0);
    stream::read_full(client, &mut body[have..], deadline).map_err(|_| 400u16)?;
    Ok(Request { op, weights, body })
}

fn send(s: &mut dyn stream::Stream, op: u8, body: &[u8], until: Instant) -> io::Result<()> {
    let mut header = *b"ZG1\0\0\0\0\0";
    header[3] = op;
    header[4..].copy_from_slice(&(body.len() as u32).to_be_bytes());
    stream::write_full(s, &header, until)?;
    stream::write_full(s, body, until)
}

fn exchange(s: &mut dyn stream::GateSocket, req: &Request, store: &Path, tcg: bool) -> io::Result<Option<Vec<u8>>> {
    let long_wait = req.op == 4 || (req.op == 2 && tcg);
    let until = Instant::now() + if long_wait { Duration::from_secs(3600) } else { LIMIT };
    send(s, req.op, &req.body, until)?;
    if let Some(id) = &req.weights {
        let mut reader = s.duplicate()?;
        return std::thread::scope(|scope| {
            let read = scope.spawn(move || {
                let result = reply(&mut *reader, 4, until);
                if !matches!(result, Ok(Some(_))) {
                    reader.disconnect();
                }
                result
            });
            let sent = upload(s, &store.join(id), until);
            if sent.is_err() {
                s.disconnect();
            }
            let response = read.join().map_err(|_| io::Error::other("gate reader panicked"))??;
            if response.is_some() {
                sent?;
            }
            Ok(response)
        });
    }
    if req.op == 6 {
        return Ok(Some(vec![]));
    }
    reply(s, req.op, until)
}

fn upload(s: &mut dyn stream::Stream, dir: &Path, until: Instant) -> io::Result<()> {
    let mut buf = vec![0; MIB + 16];
    for j in 0..CHUNKS {
        let size = match (HOOKS, j == CHUNKS - 1) {
            (true, true) => 256,
            (true, false) => 512,
            (false, true) => 672000,
            (false, false) => MIB,
        } + 16;
        let mut file = File::open(dir.join(format!("{j:04}")))?;
        if file.metadata()?.len() != size as u64 {
            return Err(io::Error::other("invalid weights chunk size"));
        }
        file.read_exact(&mut buf[..size])?;
        send(s, 3, &buf[..size], until)?;
    }
    Ok(())
}

fn reply(s: &mut dyn stream::Stream, op: u8, until: Instant) -> io::Result<Option<Vec<u8>>> {
    let mut h = [0; 8];
    stream::read_full(s, &mut h, until)?;
    let n = u32::from_be_bytes(h[4..].try_into().unwrap()) as usize;
    if &h[..3] == b"ZG1" {
        match (op, h[3], n) {
            (_, 0x84, 0) => return Ok(None),
            (1, 0x81, 1..=12288) | (4, 0x85, 21) | (2, 0x82, 13881) => {
                let mut body = vec![0; n];
                stream::read_full(s, &mut body, until)?;
                return Ok(Some(body));
            }
            _ => (),
        }
    }
    Err(io::Error::other("invalid gate reply"))
}

pub fn run() -> Result<(), Box<dyn std::error::Error>> {
    let args: Vec<_> = std::env::args().skip(2).collect();
    let [listen, store, mode, address, term @ ..] = args.as_slice() else {
        return Err("usage: gate HTTP_BIND WEIGHTS_STORE (--unix PATH | --cid CID) TERMINATOR [ARG ...]".into());
    };
    let (program, argv) = term.split_first().ok_or("missing enclave termination command")?;
    let tcg = mode == "--unix" && std::env::var("ZDR_GATE_QEMU_TCG").as_deref() == Ok("1");
    let listener = TcpListener::bind(listen)?;
    // On Nitro (--cid), bind the session port before announcing readiness, so a launcher can
    // start `nitro-cli run-enclave` as soon as this line appears. nitro-cli owns port 9000.
    let session = match mode.as_str() {
        "--cid" => Some((stream::Vsock::gate_listener()?, address.parse::<u32>()?)),
        "--unix" => None,
        _ => return Err("expected --unix or --cid".into()),
    };
    println!("zdr-relay listening on {}", listener.local_addr()?);
    let mut gate: Box<dyn stream::GateSocket> = match &session {
        Some((vsock, cid)) => Box::new(stream::Vsock::accept_gate(vsock, *cid)?),
        None => Box::new(UnixListener::bind(address)?.accept()?.0),
    };
    drop(session);
    let mut phase = 1;
    let mut ending_client = None;
    let session = (|| -> io::Result<()> {
        for client in listener.incoming() {
            let mut client = client?;
            client.set_write_timeout(Some(Duration::from_secs(30)))?;
            let req = match request(&mut client) {
                Ok(r) if r.op == phase || (phase == 2 && r.op == 6) => r,
                res => {
                    let status = res.err().unwrap_or(409);
                    let _ = client.write_all(&http::response(status, None, None, &[]));
                    continue;
                }
            };
            let result = exchange(&mut *gate, &req, Path::new(store), tcg);
            let (status, body) = match &result {
                Ok(Some(b)) => (200, b.as_slice()),
                _ => (502, &[][..]),
            };
            if req.op == 6 {
                // Report success only after the operator's termination command has succeeded.
                result?;
                ending_client = Some(client);
                break;
            }
            let sent = client.write_all(&http::response(status, Some("application/octet-stream"), None, body));
            if result?.is_some() {
                phase = if req.op == 1 { 4 } else { 2 };
            } else if req.op == 4 {
                break;
            }
            sent?;
        }
        Ok(())
    })();
    drop(gate);
    let terminated = terminate(program, argv);
    if let Some(mut client) = ending_client {
        client.write_all(&http::response(
            if terminated.is_ok() { 200 } else { 502 },
            None,
            None,
            &[],
        ))?;
    }
    terminated?;
    session?;
    Ok(())
}

fn terminate(program: &str, argv: &[String]) -> io::Result<()> {
    if Command::new(program).args(argv).status()?.success() {
        Ok(())
    } else {
        Err(io::Error::other("enclave termination failed"))
    }
}

#[cfg(all(test, not(feature = "test-hooks")))]
mod tests {
    use super::*;
    use std::os::{fd::AsRawFd, unix::net::UnixStream};

    #[test]
    fn fail_interrupts_blocked_release_chunk_writer() {
        let dir = std::env::temp_dir().join(format!("zdr-upload-fail-{}", std::process::id()));
        let weights = "0123456789abcdef0123456789abcdef";
        std::fs::create_dir(&dir).unwrap();
        std::fs::create_dir(dir.join(weights)).unwrap();
        File::create(dir.join(weights).join("0000"))
            .unwrap()
            .set_len((MIB + 16) as u64)
            .unwrap();
        let (mut relay, mut gate) = UnixStream::pair().unwrap();
        let size = 8192_i32;
        // SAFETY: relay owns the Unix socket and size lives through setsockopt.
        let rc = unsafe {
            libc::setsockopt(
                relay.as_raw_fd(),
                libc::SOL_SOCKET,
                libc::SO_SNDBUF,
                (&size as *const i32).cast(),
                std::mem::size_of_val(&size) as libc::socklen_t,
            )
        };
        assert_eq!(rc, 0);
        let (done, received) = std::sync::mpsc::channel();
        let thread = std::thread::spawn(move || {
            let mut load = [0; 105];
            gate.read_exact(&mut load).unwrap();
            assert_eq!(&load[..8], b"ZG1\x04\x00\x00\x00\x61");
            // Keep the socket open without consuming the rest of the first 1 MiB chunk.
            let mut header = [0; 8];
            gate.read_exact(&mut header).unwrap();
            assert_eq!(&header, b"ZG1\x03\x00\x10\x00\x10");
            gate.write_all(b"ZG1\x84\x00\x00\x00\x00").unwrap();
            received.recv_timeout(Duration::from_secs(3)).unwrap();
        });
        let load = Request {
            op: 4,
            body: vec![0; 97],
            weights: Some(weights.into()),
        };
        let result = exchange(&mut relay, &load, &dir, false);
        let _ = done.send(());
        std::fs::remove_dir_all(dir).unwrap();
        thread.join().unwrap();
        assert!(result.unwrap().is_none());
    }
}
