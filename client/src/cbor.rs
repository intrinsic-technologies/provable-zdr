//! Strict CBOR (RFC 8949) subset used by the verifier.
//!
//! Accepted: unsigned and negative integers, byte strings, text strings (valid UTF-8), arrays,
//! maps, tags, and the simple values false, true and null. Rejected always: indefinite lengths
//! (except the AWS NSM payload's top-level map, `decode_nsm_payload`),
//! non-shortest ("non-preferred") argument encodings, floats, undefined and other simple values,
//! duplicate map keys, nesting deeper than `MAX_DEPTH`, and trailing bytes after the top item.
//! In canonical mode (RFC 8949 section 4.2.1) map keys must also be in strictly ascending
//! bytewise order of their encodings, and tags are rejected.

use std::fmt;

pub const MAX_DEPTH: usize = 16;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Value {
    Uint(u64),
    /// Negative integer `-1 - n`.
    Nint(u64),
    Bytes(Vec<u8>),
    Text(String),
    Array(Vec<Value>),
    /// Entries in encoded order.
    Map(Vec<(Value, Value)>),
    Tag(u64, Box<Value>),
    Bool(bool),
    Null,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CborError(pub String);

impl fmt::Display for CborError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.0)
    }
}

fn err<T>(m: impl Into<String>) -> Result<T, CborError> {
    Err(CborError(m.into()))
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mode {
    /// Deterministic encoding: sorted map keys, no tags.
    Canonical,
    /// Well-formed and preferred-serialization only (used for AWS NSM payloads, whose map key
    /// order is the producer's struct order, not canonical order).
    Strict,
}

/// Decode exactly one item covering all of `buf`.
pub fn decode(buf: &[u8], mode: Mode) -> Result<Value, CborError> {
    let mut d = Decoder { buf, pos: 0, mode };
    let v = d.item(0)?;
    if d.pos != buf.len() {
        return err(format!("{} trailing bytes", buf.len() - d.pos));
    }
    Ok(v)
}

/// Decode an AWS NSM attestation payload. Real AWS documents encode the
/// payload's top-level map either with a definite length (the 2022-2023 documents in
/// test-vectors/real-aws) or with an indefinite length, 0xBF ... 0xFF (our m7a document of
/// 2026-12-01); QEMU's NSM uses a definite length. This is the one exception to "indefinite lengths
/// rejected": only that top-level map may be indefinite, every item inside it is decoded in strict
/// mode (definite lengths only), duplicate keys are rejected, and the break must be the last byte.
/// Any other payload is decoded by `decode` in strict mode. There is no canonical form of this
/// decoder: an indefinite-length map is never canonical. The COSE signature covers the payload bytes
/// as received, so accepting this encoding changes parsing only.
pub fn decode_nsm_payload(buf: &[u8]) -> Result<Value, CborError> {
    let mode = Mode::Strict;
    if buf.first() != Some(&0xbf) {
        return decode(buf, mode);
    }
    let mut d = Decoder { buf, pos: 1, mode };
    let mut v: Vec<(Value, Value)> = Vec::new();
    let mut key_spans: Vec<(usize, usize)> = Vec::new();
    loop {
        match buf.get(d.pos) {
            None => return err("indefinite-length map without break"),
            Some(0xff) => {
                d.pos += 1;
                break;
            }
            Some(_) => {}
        }
        let ks = d.pos;
        let k = d.item(1)?;
        let ke = d.pos;
        if key_spans.iter().any(|&(ps, pe)| buf[ps..pe] == buf[ks..ke]) {
            return err("duplicate map key");
        }
        key_spans.push((ks, ke));
        let val = d.item(1)?;
        v.push((k, val));
    }
    if d.pos != buf.len() {
        return err(format!("{} trailing bytes", buf.len() - d.pos));
    }
    Ok(Value::Map(v))
}

struct Decoder<'a> {
    buf: &'a [u8],
    pos: usize,
    mode: Mode,
}

impl Decoder<'_> {
    fn take(&mut self, n: usize) -> Result<&[u8], CborError> {
        if self.buf.len() - self.pos < n {
            return err("truncated");
        }
        let s = &self.buf[self.pos..self.pos + n];
        self.pos += n;
        Ok(s)
    }

    fn head(&mut self) -> Result<(u8, u64), CborError> {
        let b = self.take(1)?[0];
        let major = b >> 5;
        let ai = b & 0x1f;
        let arg = match ai {
            0..=23 => ai as u64,
            24 => {
                let v = self.take(1)?[0] as u64;
                if v < 24 {
                    return err("non-preferred 1-byte argument");
                }
                v
            }
            25 => {
                let s = self.take(2)?;
                let v = u16::from_be_bytes([s[0], s[1]]) as u64;
                if v <= 0xff {
                    return err("non-preferred 2-byte argument");
                }
                v
            }
            26 => {
                let s = self.take(4)?;
                let v = u32::from_be_bytes([s[0], s[1], s[2], s[3]]) as u64;
                if v <= 0xffff {
                    return err("non-preferred 4-byte argument");
                }
                v
            }
            27 => {
                let s = self.take(8)?;
                let v = u64::from_be_bytes(s.try_into().unwrap());
                if v <= 0xffff_ffff {
                    return err("non-preferred 8-byte argument");
                }
                v
            }
            31 => return err("indefinite length or break"),
            _ => return err("reserved additional information"),
        };
        Ok((major, arg))
    }

    fn len(&self, arg: u64) -> Result<usize, CborError> {
        // Every element needs at least one byte, so a length beyond the input is malformed.
        if arg > (self.buf.len() - self.pos) as u64 {
            return err("length exceeds input");
        }
        Ok(arg as usize)
    }

    fn item(&mut self, depth: usize) -> Result<Value, CborError> {
        if depth > MAX_DEPTH {
            return err("nesting too deep");
        }
        let (major, arg) = self.head()?;
        match major {
            0 => Ok(Value::Uint(arg)),
            1 => Ok(Value::Nint(arg)),
            2 => {
                let n = self.len(arg)?;
                Ok(Value::Bytes(self.take(n)?.to_vec()))
            }
            3 => {
                let n = self.len(arg)?;
                let s = self.take(n)?;
                match std::str::from_utf8(s) {
                    Ok(t) => Ok(Value::Text(t.to_string())),
                    Err(_) => err("invalid UTF-8 in text string"),
                }
            }
            4 => {
                let n = self.len(arg)?;
                let mut v = Vec::with_capacity(n);
                for _ in 0..n {
                    v.push(self.item(depth + 1)?);
                }
                Ok(Value::Array(v))
            }
            5 => {
                let n = self.len(arg)?;
                let mut v: Vec<(Value, Value)> = Vec::with_capacity(n);
                let mut key_spans: Vec<(usize, usize)> = Vec::with_capacity(n);
                for _ in 0..n {
                    let ks = self.pos;
                    let k = self.item(depth + 1)?;
                    let ke = self.pos;
                    let key_bytes = &self.buf[ks..ke];
                    if self.mode == Mode::Canonical {
                        if let Some(&(ps, pe)) = key_spans.last() {
                            if self.buf[ps..pe] >= *key_bytes {
                                return err("map keys not in canonical order (or duplicate)");
                            }
                        }
                    } else if key_spans.iter().any(|&(ps, pe)| &self.buf[ps..pe] == key_bytes) {
                        return err("duplicate map key");
                    }
                    key_spans.push((ks, ke));
                    let val = self.item(depth + 1)?;
                    v.push((k, val));
                }
                Ok(Value::Map(v))
            }
            6 => {
                if self.mode == Mode::Canonical {
                    return err("tag in canonical item");
                }
                let inner = self.item(depth + 1)?;
                Ok(Value::Tag(arg, Box::new(inner)))
            }
            7 => match arg {
                20 => Ok(Value::Bool(false)),
                21 => Ok(Value::Bool(true)),
                22 => Ok(Value::Null),
                _ => err("float or unsupported simple value"),
            },
            _ => unreachable!(),
        }
    }
}

fn put_head(out: &mut Vec<u8>, major: u8, arg: u64) {
    let m = major << 5;
    if arg < 24 {
        out.push(m | arg as u8);
    } else if arg <= 0xff {
        out.push(m | 24);
        out.push(arg as u8);
    } else if arg <= 0xffff {
        out.push(m | 25);
        out.extend_from_slice(&(arg as u16).to_be_bytes());
    } else if arg <= 0xffff_ffff {
        out.push(m | 26);
        out.extend_from_slice(&(arg as u32).to_be_bytes());
    } else {
        out.push(m | 27);
        out.extend_from_slice(&arg.to_be_bytes());
    }
}

fn enc(v: &Value, out: &mut Vec<u8>, sort: bool) {
    match v {
        Value::Uint(n) => put_head(out, 0, *n),
        Value::Nint(n) => put_head(out, 1, *n),
        Value::Bytes(b) => {
            put_head(out, 2, b.len() as u64);
            out.extend_from_slice(b);
        }
        Value::Text(t) => {
            put_head(out, 3, t.len() as u64);
            out.extend_from_slice(t.as_bytes());
        }
        Value::Array(a) => {
            put_head(out, 4, a.len() as u64);
            for x in a {
                enc(x, out, sort);
            }
        }
        Value::Map(m) => {
            put_head(out, 5, m.len() as u64);
            let mut items: Vec<(Vec<u8>, Vec<u8>)> = m
                .iter()
                .map(|(k, v)| {
                    let mut kb = Vec::new();
                    enc(k, &mut kb, sort);
                    let mut vb = Vec::new();
                    enc(v, &mut vb, sort);
                    (kb, vb)
                })
                .collect();
            if sort {
                items.sort_by(|a, b| a.0.cmp(&b.0));
            }
            for (k, v) in items {
                out.extend_from_slice(&k);
                out.extend_from_slice(&v);
            }
        }
        Value::Tag(t, inner) => {
            put_head(out, 6, *t);
            enc(inner, out, sort);
        }
        Value::Bool(false) => out.push(0xf4),
        Value::Bool(true) => out.push(0xf5),
        Value::Null => out.push(0xf6),
    }
}

/// Canonical (deterministic) encoding: map keys sorted bytewise by their encodings.
pub fn encode_canonical(v: &Value) -> Vec<u8> {
    let mut out = Vec::new();
    enc(v, &mut out, true);
    out
}

/// Preferred serialization with map entries in the given order (NSM payload layout).
pub fn encode_ordered(v: &Value) -> Vec<u8> {
    let mut out = Vec::new();
    enc(v, &mut out, false);
    out
}

// ---- builders and accessors -------------------------------------------------------------

pub fn text(s: &str) -> Value {
    Value::Text(s.to_string())
}

pub fn map(entries: Vec<(&str, Value)>) -> Value {
    Value::Map(entries.into_iter().map(|(k, v)| (text(k), v)).collect())
}

impl Value {
    pub fn as_map(&self) -> Option<&Vec<(Value, Value)>> {
        match self {
            Value::Map(m) => Some(m),
            _ => None,
        }
    }
    pub fn as_array(&self) -> Option<&Vec<Value>> {
        match self {
            Value::Array(a) => Some(a),
            _ => None,
        }
    }
    pub fn as_bytes(&self) -> Option<&[u8]> {
        match self {
            Value::Bytes(b) => Some(b),
            _ => None,
        }
    }
    pub fn as_text(&self) -> Option<&str> {
        match self {
            Value::Text(t) => Some(t),
            _ => None,
        }
    }
    pub fn as_uint(&self) -> Option<u64> {
        match self {
            Value::Uint(n) => Some(*n),
            _ => None,
        }
    }
}

/// A map whose keys are all text strings, viewed by key. Construction fails on a non-text key.
pub struct TextMap<'a> {
    pub entries: Vec<(&'a str, &'a Value)>,
}

impl<'a> TextMap<'a> {
    pub fn new(v: &'a Value) -> Result<Self, String> {
        let m = v.as_map().ok_or("not a map")?;
        let mut entries = Vec::with_capacity(m.len());
        for (k, val) in m {
            let k = k.as_text().ok_or("non-text map key")?;
            entries.push((k, val));
        }
        Ok(TextMap { entries })
    }
    pub fn keys(&self) -> Vec<&'a str> {
        self.entries.iter().map(|(k, _)| *k).collect()
    }
    pub fn get(&self, k: &str) -> Option<&'a Value> {
        self.entries.iter().find(|(kk, _)| *kk == k).map(|(_, v)| *v)
    }
    /// The key set must equal `expected` exactly.
    pub fn require_keys(&self, expected: &[&str]) -> Result<(), String> {
        let mut have: Vec<&str> = self.keys();
        have.sort_unstable();
        let mut want: Vec<&str> = expected.to_vec();
        want.sort_unstable();
        if have != want {
            let extra: Vec<&str> = have.iter().filter(|k| !want.contains(k)).cloned().collect();
            let missing: Vec<&str> = want.iter().filter(|k| !have.contains(k)).cloned().collect();
            return Err(format!("key set mismatch: extra {extra:?}, missing {missing:?}"));
        }
        Ok(())
    }
    pub fn bytes(&self, k: &str) -> Result<&'a [u8], String> {
        self.get(k).and_then(|v| v.as_bytes()).ok_or(format!("{k}: expected bstr"))
    }
    pub fn bytes_n<const N: usize>(&self, k: &str) -> Result<[u8; N], String> {
        let b = self.bytes(k)?;
        b.try_into().map_err(|_| format!("{k}: expected bstr of {N} bytes, got {}", b.len()))
    }
    pub fn text(&self, k: &str) -> Result<&'a str, String> {
        self.get(k).and_then(|v| v.as_text()).ok_or(format!("{k}: expected tstr"))
    }
    pub fn uint(&self, k: &str) -> Result<u64, String> {
        self.get(k).and_then(|v| v.as_uint()).ok_or(format!("{k}: expected uint"))
    }
    pub fn array(&self, k: &str) -> Result<&'a Vec<Value>, String> {
        self.get(k).and_then(|v| v.as_array()).ok_or(format!("{k}: expected array"))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn nsm_payload_top_level_indefinite_map() {
        // {"a": 1, "b": h'00'} as AWS encodes it, and the same map with definite length.
        let indef = [0xbf, 0x61, b'a', 0x01, 0x61, b'b', 0x41, 0x00, 0xff];
        let def = [0xa2, 0x61, b'a', 0x01, 0x61, b'b', 0x41, 0x00];
        let want = decode(&def, Mode::Strict).unwrap();
        assert_eq!(decode_nsm_payload(&indef).unwrap(), want);
        assert_eq!(decode_nsm_payload(&def).unwrap(), want);
        assert!(decode(&indef, Mode::Strict).is_err());
        assert!(decode(&indef, Mode::Canonical).is_err());
        // The empty map, in both encodings.
        assert_eq!(decode_nsm_payload(&[0xbf, 0xff]).unwrap(), Value::Map(vec![]));
        assert_eq!(decode_nsm_payload(&[0xa0]).unwrap(), Value::Map(vec![]));
        // No break, trailing bytes, a duplicate key, and a nested indefinite item stay rejected.
        assert!(decode_nsm_payload(&indef[..8]).is_err());
        assert!(decode_nsm_payload(&[&indef[..], &[0x00]].concat()).is_err());
        assert!(decode_nsm_payload(&[0xbf, 0x61, b'a', 0x01, 0x61, b'a', 0x02, 0xff]).is_err());
        assert!(decode_nsm_payload(&[0xbf, 0x61, b'a', 0x9f, 0xff, 0xff]).is_err());
        assert!(decode_nsm_payload(&[0xbf, 0x61, b'a', 0xbf, 0xff, 0xff]).is_err());
        assert!(decode_nsm_payload(&[0xbf, 0x61, b'a', 0x5f, 0x41, 0x00, 0xff, 0xff]).is_err());
        assert!(decode_nsm_payload(&[0xbf, 0x61, b'a', 0x7f, 0x61, b'x', 0xff, 0xff]).is_err());
        assert!(decode_nsm_payload(&[0xbf, 0x7f, 0x61, b'a', 0xff, 0x01, 0xff]).is_err());
        // A break where a value must be: a key without its value.
        assert!(decode_nsm_payload(&[0xbf, 0x61, b'a', 0xff]).is_err());
        // Only a map may be indefinite at the top level.
        assert!(decode_nsm_payload(&[0x9f, 0x01, 0xff]).is_err());
        assert!(decode_nsm_payload(&[0x5f, 0x41, 0x00, 0xff]).is_err());
    }

    #[test]
    fn rejects_non_preferred_and_indefinite() {
        assert!(decode(&[0x18, 0x05], Mode::Strict).is_err());
        assert!(decode(&[0x19, 0x00, 0xff], Mode::Strict).is_err());
        assert!(decode(&[0x5f, 0x41, 0x00, 0xff], Mode::Strict).is_err());
        assert!(decode(&[0x9f, 0xff], Mode::Strict).is_err());
        assert!(decode(&[0xf9, 0x3c, 0x00], Mode::Strict).is_err()); // half float
        assert!(decode(&[0xf7], Mode::Strict).is_err()); // undefined
        assert!(decode(&[0x01, 0x02], Mode::Strict).is_err()); // trailing
        assert_eq!(decode(&[0x18, 0x18], Mode::Strict).unwrap(), Value::Uint(24));
    }

    #[test]
    fn canonical_order_and_duplicates() {
        // {"b":1,"a":2} is well-formed but not canonical.
        let nc = [0xa2, 0x61, b'b', 0x01, 0x61, b'a', 0x02];
        assert!(decode(&nc, Mode::Strict).is_ok());
        assert!(decode(&nc, Mode::Canonical).is_err());
        let dup = [0xa2, 0x61, b'a', 0x01, 0x61, b'a', 0x02];
        assert!(decode(&dup, Mode::Strict).is_err());
        assert!(decode(&dup, Mode::Canonical).is_err());
        let v = map(vec![("zz", Value::Uint(1)), ("b", Value::Uint(2)), ("a", Value::Uint(3))]);
        let c = encode_canonical(&v);
        // length-first: "a" < "b" < "zz"
        assert_eq!(c, vec![0xa3, 0x61, b'a', 3, 0x61, b'b', 2, 0x62, b'z', b'z', 1]);
        assert!(decode(&c, Mode::Canonical).is_ok());
    }

    #[test]
    fn tags() {
        let t = [0xd2, 0x80];
        assert!(decode(&t, Mode::Canonical).is_err());
        assert_eq!(decode(&t, Mode::Strict).unwrap(), Value::Tag(18, Box::new(Value::Array(vec![]))));
    }

    #[test]
    fn roundtrip_large_ints() {
        for n in [0u64, 23, 24, 255, 256, 65535, 65536, 0xffff_ffff, 0x1_0000_0000, u64::MAX] {
            let e = encode_canonical(&Value::Uint(n));
            assert_eq!(decode(&e, Mode::Canonical).unwrap(), Value::Uint(n));
        }
    }
}
