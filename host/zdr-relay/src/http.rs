//! Just enough HTTP/1.1 for the gate endpoints (README.md section 10): where a request head ends, and
//! the response. `gate.rs` parses the request line and the headers it needs itself.

/// Cap on the request line plus headers, including the final CRLF CRLF.
pub const MAX_HEAD: usize = 8192;

/// Where the head ends (index just past CRLF CRLF), Ok(None) if more bytes are needed, or 431.
pub fn find_head_end(buf: &[u8]) -> Result<Option<usize>, u16> {
    match buf.windows(4).position(|w| w == b"\r\n\r\n") {
        Some(i) if i + 4 <= MAX_HEAD => Ok(Some(i + 4)),
        Some(_) => Err(431),
        None if buf.len() >= MAX_HEAD => Err(431),
        None => Ok(None),
    }
}

fn reason(status: u16) -> &'static str {
    match status {
        200 => "OK",
        400 => "Bad Request",
        404 => "Not Found",
        405 => "Method Not Allowed",
        408 => "Request Timeout",
        411 => "Length Required",
        431 => "Request Header Fields Too Large",
        502 => "Bad Gateway",
        503 => "Service Unavailable",
        505 => "HTTP Version Not Supported",
        _ => "Error",
    }
}

/// A complete response. Every response carries Content-Length and `Connection: close`.
pub fn response(status: u16, content_type: Option<&str>, allow: Option<&str>, body: &[u8]) -> Vec<u8> {
    let mut head = format!("HTTP/1.1 {status} {}\r\n", reason(status));
    if let Some(ct) = content_type {
        head += &format!("Content-Type: {ct}\r\n");
    }
    if let Some(allow) = allow {
        head += &format!("Allow: {allow}\r\n");
    }
    head += &format!("Content-Length: {}\r\nConnection: close\r\n\r\n", body.len());
    let mut out = head.into_bytes();
    out.extend_from_slice(body);
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn head_end_and_oversize() {
        assert_eq!(find_head_end(b""), Ok(None));
        assert_eq!(find_head_end(b"GET / HTTP/1.1\r\n"), Ok(None));
        assert_eq!(find_head_end(b"GET / HTTP/1.1\r\n\r\nbody"), Ok(Some(18)));
        let mut big = b"GET / HTTP/1.1\r\nX: ".to_vec();
        big.resize(MAX_HEAD - 4, b'a');
        big.extend_from_slice(b"\r\n\r\n");
        assert_eq!(find_head_end(&big), Ok(Some(MAX_HEAD)));
        let mut over = big[..MAX_HEAD - 4].to_vec();
        over.extend_from_slice(b"a\r\n\r\n");
        assert_eq!(find_head_end(&over), Err(431));
        assert_eq!(find_head_end(&over[..MAX_HEAD]), Err(431));
        assert_eq!(find_head_end(&vec![b'a'; MAX_HEAD - 1]), Ok(None));
    }

    #[test]
    fn response_format() {
        let r = response(200, Some("application/cbor"), None, b"abc");
        assert_eq!(
            r,
            b"HTTP/1.1 200 OK\r\nContent-Type: application/cbor\r\nContent-Length: 3\r\nConnection: close\r\n\r\nabc"
        );
        let r = response(405, None, Some("POST"), b"");
        assert_eq!(
            r,
            b"HTTP/1.1 405 Method Not Allowed\r\nAllow: POST\r\nContent-Length: 0\r\nConnection: close\r\n\r\n"
        );
    }
}
