//! Minimal HTTP/1.1 client for the relay's gate endpoints, `POST /v3/{session,load,req,end}`
//! (README.md section 10). Plain `http://host:port` only; every body is public data or
//! ciphertext. The client never requests anything else from the operator (no pins or keys).

use std::io::{Read, Write};
use std::net::{TcpStream, ToSocketAddrs};
use std::time::Duration;

pub const MAX_BODY: usize = 65_536;

pub struct Response {
    pub status: u16,
    pub body: Vec<u8>,
}

pub fn parse_base(url: &str) -> Result<(String, u16), String> {
    let rest = url.strip_prefix("http://").ok_or("relay URL must start with http://")?;
    let hostport = rest.trim_end_matches('/');
    if hostport.contains('/') || hostport.is_empty() {
        return Err("relay URL must be http://host:port with no path".into());
    }
    let (host, port) = match hostport.rsplit_once(':') {
        Some((h, p)) => (h.to_string(), p.parse::<u16>().map_err(|_| "bad port")?),
        None => (hostport.to_string(), 80),
    };
    Ok((host, port))
}

fn request(base: &str, method: &str, path: &str, ctype: Option<&str>, weights: Option<&str>, body: &[u8], timeout: Duration) -> Result<Response, String> {
    let (host, port) = parse_base(base)?;
    let addr = (host.as_str(), port).to_socket_addrs().map_err(|e| format!("resolve {host}: {e}"))?.next().ok_or("no address")?;
    let mut s = TcpStream::connect_timeout(&addr, Duration::from_secs(10)).map_err(|e| format!("connect {addr}: {e}"))?;
    s.set_read_timeout(Some(timeout)).ok();
    s.set_write_timeout(Some(Duration::from_secs(30))).ok();
    let mut req = format!("{method} {path} HTTP/1.1\r\nHost: {host}:{port}\r\nConnection: close\r\nContent-Length: {}\r\n", body.len());
    if let Some(c) = ctype {
        req.push_str(&format!("Content-Type: {c}\r\n"));
    }
    if let Some(id) = weights {
        if id.len() != 32 || !id.bytes().all(|b| b.is_ascii_hexdigit()) {
            return Err("invalid weights id".into());
        }
        req.push_str(&format!("X-Weights-Id: {id}\r\n"));
    }
    req.push_str("\r\n");
    let mut out = req.into_bytes();
    out.extend_from_slice(body);
    s.write_all(&out).map_err(|e| format!("send: {e}"))?;
    let mut buf = Vec::new();
    s.take((MAX_BODY + 16_384) as u64).read_to_end(&mut buf).map_err(|e| format!("receive: {e}"))?;
    parse_response(&buf)
}

pub fn parse_response(buf: &[u8]) -> Result<Response, String> {
    let end = buf.windows(4).position(|w| w == b"\r\n\r\n").ok_or("no end of headers")?;
    let head = std::str::from_utf8(&buf[..end]).map_err(|_| "non-ASCII headers")?;
    let mut lines = head.split("\r\n");
    let sl = lines.next().ok_or("empty response")?;
    let mut parts = sl.splitn(3, ' ');
    let ver = parts.next().unwrap_or("");
    if ver != "HTTP/1.1" && ver != "HTTP/1.0" {
        return Err(format!("bad status line {sl:?}"));
    }
    let status: u16 = parts.next().and_then(|c| c.parse().ok()).ok_or("bad status code")?;
    let mut clen = None;
    for l in lines {
        let (k, v) = l.split_once(':').ok_or("bad header line")?;
        let v = v.trim();
        if k.eq_ignore_ascii_case("content-length") {
            clen = Some(v.parse::<usize>().map_err(|_| "bad content-length")?);
        } else if k.eq_ignore_ascii_case("transfer-encoding") {
            return Err("transfer-encoding not supported".into());
        }
    }
    let body = &buf[end + 4..];
    let clen = clen.ok_or("no content-length")?;
    if clen > MAX_BODY || body.len() != clen {
        return Err(format!("body length {} != content-length {clen}", body.len()));
    }
    Ok(Response { status, body: body.to_vec() })
}

pub fn gate_post(base: &str, op: &str, weights: Option<&str>, body: &[u8]) -> Result<Vec<u8>, String> {
    let tcg_request = op == "req" && cfg!(feature = "dev-unsigned")
        && std::env::var("ZDR_GATE_QEMU_TCG").as_deref() == Ok("1");
    let timeout = Duration::from_secs(if op == "load" || tcg_request { 3630 } else { 550 });
    let r = request(base, "POST", &format!("/v3/{op}"), Some("application/octet-stream"), weights, body, timeout)?;
    if r.status != 200 { return Err(format!("gate {op}: HTTP {}", r.status)); }
    Ok(r.body)
}
