//! Fixed-shape CBOR encoder and bounded decoder.
//!
//! Two layers:
//! * a small CBOR core ([`Encoder`], [`Dec`]): definite lengths only, no tags, no floats, the only simple values are
//!   false/true/null. The encoder always emits the shortest head (RFC 8949 §4.2.1). The decoder never allocates,
//!   never reads past its input, and in canonical mode rejects non-shortest heads.
//! * the NSM protocol ([`Request`], [`decode_response`]): the request shapes of aws-nitro-enclaves-nsm-api
//!   (serde externally-tagged enums) and a decoder that accepts exactly the expected response variant or `Error`,
//!   with every key required, no unknown or duplicate key, and every length bounded.
//!
//! The NSM shapes were checked against aws-nitro-enclaves-nsm-api `src/api/mod.rs` (its pinned serde_cbor vectors are
//! reproduced in the tests) and QEMU `hw/virtio/virtio-nsm.c` (which orders map keys differently; the decoder accepts
//! any key order). LockPCRs is deliberately not encodable: its range always starts at PCR0.
#![no_std]
#![forbid(unsafe_code)]

#[cfg(feature = "alloc")]
extern crate alloc;

/// NSM_REQUEST_MAX_SIZE (include/uapi/linux/nsm.h).
pub const REQUEST_MAX: usize = 0x1000;
/// NSM_RESPONSE_MAX_SIZE (include/uapi/linux/nsm.h).
pub const RESPONSE_MAX: usize = 0x3000;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Error {
    /// The output buffer is full.
    Overflow,
    /// The input ended inside an item.
    Truncated,
    /// Not well-formed for this profile (indefinite length, reserved head, tag, float, non-shortest in canonical mode).
    Malformed,
    /// Well-formed CBOR with the wrong shape (type, key set, variant).
    Shape,
    /// A length or count above the bound for that field.
    TooLarge,
    /// Bytes after the top-level item.
    Trailing,
}
pub type Result<T> = core::result::Result<T, Error>;

pub const MAJOR_UINT: u8 = 0;
pub const MAJOR_BSTR: u8 = 2;
pub const MAJOR_TSTR: u8 = 3;
pub const MAJOR_ARRAY: u8 = 4;
pub const MAJOR_MAP: u8 = 5;
pub const MAJOR_SIMPLE: u8 = 7;

// ------------------------------------------------------------------------------------------------ encoder

/// A CBOR sink. Every head is written in its shortest form.
pub trait Encoder {
    fn put(&mut self, b: &[u8]) -> Result<()>;

    fn head(&mut self, major: u8, v: u64) -> Result<()> {
        let m = major << 5;
        if v < 24 {
            self.put(&[m | v as u8])
        } else if v <= 0xff {
            self.put(&[m | 24, v as u8])
        } else if v <= 0xffff {
            let b = (v as u16).to_be_bytes();
            self.put(&[m | 25, b[0], b[1]])
        } else if v <= 0xffff_ffff {
            let b = (v as u32).to_be_bytes();
            self.put(&[m | 26, b[0], b[1], b[2], b[3]])
        } else {
            self.put(&[m | 27])?;
            self.put(&v.to_be_bytes())
        }
    }
    fn uint(&mut self, v: u64) -> Result<()> {
        self.head(MAJOR_UINT, v)
    }
    fn bstr(&mut self, b: &[u8]) -> Result<()> {
        self.head(MAJOR_BSTR, b.len() as u64)?;
        self.put(b)
    }
    fn tstr(&mut self, s: &str) -> Result<()> {
        self.head(MAJOR_TSTR, s.len() as u64)?;
        self.put(s.as_bytes())
    }
    fn array(&mut self, n: u64) -> Result<()> {
        self.head(MAJOR_ARRAY, n)
    }
    fn map(&mut self, n: u64) -> Result<()> {
        self.head(MAJOR_MAP, n)
    }
    fn bool(&mut self, b: bool) -> Result<()> {
        self.put(&[if b { 0xf5 } else { 0xf4 }])
    }
    fn null(&mut self) -> Result<()> {
        self.put(&[0xf6])
    }
    /// Splice an already-encoded item.
    fn raw(&mut self, b: &[u8]) -> Result<()> {
        self.put(b)
    }
}

/// Encoder over a caller-provided fixed buffer.
pub struct FixedBuf<'a> {
    buf: &'a mut [u8],
    n: usize,
}
impl<'a> FixedBuf<'a> {
    pub fn new(buf: &'a mut [u8]) -> Self {
        FixedBuf { buf, n: 0 }
    }
    pub fn len(&self) -> usize {
        self.n
    }
    pub fn is_empty(&self) -> bool {
        self.n == 0
    }
}
impl Encoder for FixedBuf<'_> {
    fn put(&mut self, b: &[u8]) -> Result<()> {
        let end = self.n.checked_add(b.len()).ok_or(Error::Overflow)?;
        if end > self.buf.len() {
            return Err(Error::Overflow);
        }
        self.buf[self.n..end].copy_from_slice(b);
        self.n = end;
        Ok(())
    }
}
#[cfg(feature = "alloc")]
impl Encoder for alloc::vec::Vec<u8> {
    fn put(&mut self, b: &[u8]) -> Result<()> {
        self.extend_from_slice(b);
        Ok(())
    }
}

// ------------------------------------------------------------------------------------------------ decoder

/// Bounded decoder over a borrowed slice.
#[derive(Clone)]
pub struct Dec<'a> {
    b: &'a [u8],
    p: usize,
    canonical: bool,
}

impl<'a> Dec<'a> {
    /// Lenient on head width (QEMU's libcbor writes fixed-width integers), strict on everything else.
    pub fn new(b: &'a [u8]) -> Self {
        Dec { b, p: 0, canonical: false }
    }
    /// Additionally rejects any non-shortest head (RFC 8949 §4.2.1 preferred serialization).
    pub fn canonical(b: &'a [u8]) -> Self {
        Dec { b, p: 0, canonical: true }
    }
    pub fn pos(&self) -> usize {
        self.p
    }
    pub fn remaining(&self) -> usize {
        self.b.len() - self.p
    }
    /// The bytes consumed between two positions (for hashing a sub-item exactly as encoded).
    pub fn span(&self, from: usize) -> &'a [u8] {
        &self.b[from..self.p]
    }
    pub fn finish(&self) -> Result<()> {
        if self.p == self.b.len() { Ok(()) } else { Err(Error::Trailing) }
    }
    fn byte(&mut self) -> Result<u8> {
        let v = *self.b.get(self.p).ok_or(Error::Truncated)?;
        self.p += 1;
        Ok(v)
    }
    /// The next `n` raw bytes (bounded by the input).
    pub fn take(&mut self, n: u64) -> Result<&'a [u8]> {
        if n > self.remaining() as u64 {
            return Err(Error::Truncated);
        }
        let s = &self.b[self.p..self.p + n as usize];
        self.p += n as usize;
        Ok(s)
    }
    pub fn peek_major(&self) -> Result<u8> {
        self.b.get(self.p).map(|v| v >> 5).ok_or(Error::Truncated)
    }
    /// One head: (major type, argument). Rejects indefinite lengths, reserved additional info and tags; for major 7
    /// accepts only false, true and null.
    pub fn head(&mut self) -> Result<(u8, u64)> {
        let ib = self.byte()?;
        let major = ib >> 5;
        let ai = ib & 0x1f;
        if major == 6 {
            return Err(Error::Malformed);
        }
        if major == MAJOR_SIMPLE {
            return match ai {
                20..=22 => Ok((major, ai as u64)),
                _ => Err(Error::Malformed),
            };
        }
        let v = match ai {
            0..=23 => return Ok((major, ai as u64)),
            24 => self.byte()? as u64,
            25 => u16::from_be_bytes(self.take(2)?.try_into().unwrap()) as u64,
            26 => u32::from_be_bytes(self.take(4)?.try_into().unwrap()) as u64,
            27 => u64::from_be_bytes(self.take(8)?.try_into().unwrap()),
            _ => return Err(Error::Malformed),
        };
        if self.canonical {
            let min_ok = match ai {
                24 => v >= 24,
                25 => v > 0xff,
                26 => v > 0xffff,
                _ => v > 0xffff_ffff,
            };
            if !min_ok {
                return Err(Error::Malformed);
            }
        }
        Ok((major, v))
    }
    fn expect(&mut self, major: u8) -> Result<u64> {
        let (m, v) = self.head()?;
        if m != major { Err(Error::Shape) } else { Ok(v) }
    }
    pub fn uint(&mut self) -> Result<u64> {
        self.expect(MAJOR_UINT)
    }
    pub fn u16(&mut self) -> Result<u16> {
        u16::try_from(self.uint()?).map_err(|_| Error::TooLarge)
    }
    pub fn bstr(&mut self) -> Result<&'a [u8]> {
        let n = self.expect(MAJOR_BSTR)?;
        self.take(n)
    }
    /// A byte string of at most `max` bytes.
    pub fn bstr_max(&mut self, max: usize) -> Result<&'a [u8]> {
        let n = self.expect(MAJOR_BSTR)?;
        if n > max as u64 {
            return Err(Error::TooLarge);
        }
        self.take(n)
    }
    pub fn tstr(&mut self) -> Result<&'a str> {
        let n = self.expect(MAJOR_TSTR)?;
        core::str::from_utf8(self.take(n)?).map_err(|_| Error::Malformed)
    }
    pub fn tstr_max(&mut self, max: usize) -> Result<&'a str> {
        let n = self.expect(MAJOR_TSTR)?;
        if n > max as u64 {
            return Err(Error::TooLarge);
        }
        core::str::from_utf8(self.take(n)?).map_err(|_| Error::Malformed)
    }
    /// An array header with at most `max` entries.
    pub fn array_max(&mut self, max: u64) -> Result<u64> {
        let n = self.expect(MAJOR_ARRAY)?;
        if n > max { Err(Error::TooLarge) } else { Ok(n) }
    }
    pub fn map_max(&mut self, max: u64) -> Result<u64> {
        let n = self.expect(MAJOR_MAP)?;
        if n > max { Err(Error::TooLarge) } else { Ok(n) }
    }
    pub fn bool(&mut self) -> Result<bool> {
        match self.head()? {
            (MAJOR_SIMPLE, 20) => Ok(false),
            (MAJOR_SIMPLE, 21) => Ok(true),
            _ => Err(Error::Shape),
        }
    }
    pub fn opt_bstr_max(&mut self, max: usize) -> Result<Option<&'a [u8]>> {
        if self.b.get(self.p) == Some(&0xf6) {
            self.p += 1;
            return Ok(None);
        }
        self.bstr_max(max).map(Some)
    }
}

// ------------------------------------------------------------------------------------------------ NSM requests

/// Attestation field limits enforced by the NSM (aws-nitro-enclaves-nsm-api, nsm-lib docs).
pub const ATT_USER_DATA_MAX: usize = 512;
pub const ATT_NONCE_MAX: usize = 512;
pub const ATT_PUBLIC_KEY_MAX: usize = 1024;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Kind {
    DescribeNsm,
    DescribePcr,
    ExtendPcr,
    LockPcr,
    Attestation,
    GetRandom,
}

/// The requests the gateway sends. There is no LockPCRs.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Request<'a> {
    DescribeNsm,
    DescribePcr { index: u16 },
    ExtendPcr { index: u16, data: &'a [u8] },
    LockPcr { index: u16 },
    Attestation { user_data: Option<&'a [u8]>, nonce: Option<&'a [u8]>, public_key: Option<&'a [u8]> },
    GetRandom,
}

impl Request<'_> {
    pub fn kind(&self) -> Kind {
        match self {
            Request::DescribeNsm => Kind::DescribeNsm,
            Request::DescribePcr { .. } => Kind::DescribePcr,
            Request::ExtendPcr { .. } => Kind::ExtendPcr,
            Request::LockPcr { .. } => Kind::LockPcr,
            Request::Attestation { .. } => Kind::Attestation,
            Request::GetRandom => Kind::GetRandom,
        }
    }

    /// Encode into `out` (at most REQUEST_MAX bytes are ever produced); returns the length.
    pub fn encode(&self, out: &mut [u8]) -> Result<usize> {
        let lim = out.len().min(REQUEST_MAX);
        let mut e = FixedBuf::new(&mut out[..lim]);
        match *self {
            Request::DescribeNsm => e.tstr("DescribeNSM")?,
            Request::GetRandom => e.tstr("GetRandom")?,
            Request::DescribePcr { index } => {
                e.map(1)?;
                e.tstr("DescribePCR")?;
                e.map(1)?;
                e.tstr("index")?;
                e.uint(index as u64)?;
            }
            Request::LockPcr { index } => {
                e.map(1)?;
                e.tstr("LockPCR")?;
                e.map(1)?;
                e.tstr("index")?;
                e.uint(index as u64)?;
            }
            Request::ExtendPcr { index, data } => {
                if data.len() > 1024 {
                    return Err(Error::TooLarge);
                }
                e.map(1)?;
                e.tstr("ExtendPCR")?;
                e.map(2)?;
                e.tstr("index")?;
                e.uint(index as u64)?;
                e.tstr("data")?;
                e.bstr(data)?;
            }
            Request::Attestation { user_data, nonce, public_key } => {
                let lim = |o: Option<&[u8]>, m: usize| o.is_some_and(|b| b.len() > m);
                if lim(user_data, ATT_USER_DATA_MAX) || lim(nonce, ATT_NONCE_MAX) || lim(public_key, ATT_PUBLIC_KEY_MAX) {
                    return Err(Error::TooLarge);
                }
                e.map(1)?;
                e.tstr("Attestation")?;
                e.map(3)?;
                for (k, v) in [("user_data", user_data), ("nonce", nonce), ("public_key", public_key)] {
                    e.tstr(k)?;
                    match v {
                        Some(b) => e.bstr(b)?,
                        None => e.null()?,
                    }
                }
            }
        }
        Ok(e.len())
    }
}

// ------------------------------------------------------------------------------------------------ NSM responses

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ErrorCode {
    Success,
    InvalidArgument,
    InvalidIndex,
    InvalidResponse,
    ReadOnlyIndex,
    InvalidOperation,
    BufferTooSmall,
    InputTooLarge,
    InternalError,
}
impl ErrorCode {
    fn parse(s: &str) -> Option<Self> {
        Some(match s {
            "Success" => ErrorCode::Success,
            "InvalidArgument" => ErrorCode::InvalidArgument,
            "InvalidIndex" => ErrorCode::InvalidIndex,
            "InvalidResponse" => ErrorCode::InvalidResponse,
            "ReadOnlyIndex" => ErrorCode::ReadOnlyIndex,
            "InvalidOperation" => ErrorCode::InvalidOperation,
            "BufferTooSmall" => ErrorCode::BufferTooSmall,
            "InputTooLarge" => ErrorCode::InputTooLarge,
            "InternalError" => ErrorCode::InternalError,
            _ => return None,
        })
    }
    pub fn as_str(&self) -> &'static str {
        match self {
            ErrorCode::Success => "Success",
            ErrorCode::InvalidArgument => "InvalidArgument",
            ErrorCode::InvalidIndex => "InvalidIndex",
            ErrorCode::InvalidResponse => "InvalidResponse",
            ErrorCode::ReadOnlyIndex => "ReadOnlyIndex",
            ErrorCode::InvalidOperation => "InvalidOperation",
            ErrorCode::BufferTooSmall => "BufferTooSmall",
            ErrorCode::InputTooLarge => "InputTooLarge",
            ErrorCode::InternalError => "InternalError",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Digest {
    Sha256,
    Sha384,
    Sha512,
}

/// Bounds on response fields.
pub const PCR_DATA_MAX: usize = 64;
pub const MODULE_ID_MAX: usize = 256;
pub const LOCKED_PCRS_MAX: u64 = 64;
pub const RANDOM_MAX: usize = 256;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct NsmDescription<'a> {
    pub version_major: u16,
    pub version_minor: u16,
    pub version_patch: u16,
    pub module_id: &'a str,
    pub max_pcrs: u16,
    /// Bit i set iff PCR i is locked. Indices >= 64 are rejected.
    pub locked_pcrs: u64,
    pub digest: Digest,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Response<'a> {
    DescribeNsm(NsmDescription<'a>),
    DescribePcr { lock: bool, data: &'a [u8] },
    ExtendPcr { data: &'a [u8] },
    LockPcr,
    Attestation { document: &'a [u8] },
    GetRandom { random: &'a [u8] },
    Error(ErrorCode),
}

/// Reads one map of exactly the keys in `keys` (any order, each once; at most 32 keys) and calls `f(index, dec)` for
/// each value.
pub fn fixed_map<'a>(
    d: &mut Dec<'a>,
    keys: &[&str],
    mut f: impl FnMut(usize, &mut Dec<'a>) -> Result<()>,
) -> Result<()> {
    debug_assert!(keys.len() <= 32);
    let n = d.map_max(keys.len() as u64)?;
    if n != keys.len() as u64 {
        return Err(Error::Shape);
    }
    let mut seen = 0u32;
    for _ in 0..n {
        let k = d.tstr_max(64)?;
        let i = keys.iter().position(|x| *x == k).ok_or(Error::Shape)?;
        if seen & (1 << i) != 0 {
            return Err(Error::Shape);
        }
        seen |= 1 << i;
        f(i, d)?;
    }
    Ok(())
}

/// Decode an NSM response to a request of kind `kind`. Accepts only that variant or `Error`.
pub fn decode_response(kind: Kind, b: &[u8]) -> Result<Response<'_>> {
    if b.is_empty() {
        return Err(Error::Truncated);
    }
    if b.len() > RESPONSE_MAX {
        return Err(Error::TooLarge);
    }
    let mut d = Dec::new(b);
    let r = if d.peek_major()? == MAJOR_TSTR {
        // Unit variants are bare strings.
        let s = d.tstr_max(32)?;
        match (kind, s) {
            (Kind::LockPcr, "LockPCR") => Response::LockPcr,
            _ => return Err(Error::Shape),
        }
    } else {
        if d.map_max(1)? != 1 {
            return Err(Error::Shape);
        }
        let name = d.tstr_max(32)?;
        match (kind, name) {
            (_, "Error") => {
                let s = d.tstr_max(32)?;
                Response::Error(ErrorCode::parse(s).ok_or(Error::Shape)?)
            }
            (Kind::DescribePcr, "DescribePCR") => {
                let (mut lock, mut data) = (false, &b[..0]);
                fixed_map(&mut d, &["lock", "data"], |i, d| {
                    if i == 0 {
                        lock = d.bool()?;
                    } else {
                        data = d.bstr_max(PCR_DATA_MAX)?;
                    }
                    Ok(())
                })?;
                Response::DescribePcr { lock, data }
            }
            (Kind::ExtendPcr, "ExtendPCR") => {
                let mut data = &b[..0];
                fixed_map(&mut d, &["data"], |_, d| {
                    data = d.bstr_max(PCR_DATA_MAX)?;
                    Ok(())
                })?;
                Response::ExtendPcr { data }
            }
            (Kind::Attestation, "Attestation") => {
                let mut document = &b[..0];
                fixed_map(&mut d, &["document"], |_, d| {
                    document = d.bstr()?;
                    Ok(())
                })?;
                Response::Attestation { document }
            }
            (Kind::GetRandom, "GetRandom") => {
                let mut random = &b[..0];
                fixed_map(&mut d, &["random"], |_, d| {
                    random = d.bstr_max(RANDOM_MAX)?;
                    Ok(())
                })?;
                Response::GetRandom { random }
            }
            (Kind::DescribeNsm, "DescribeNSM") => {
                let mut v = NsmDescription {
                    version_major: 0,
                    version_minor: 0,
                    version_patch: 0,
                    module_id: "",
                    max_pcrs: 0,
                    locked_pcrs: 0,
                    digest: Digest::Sha384,
                };
                const KEYS: [&str; 7] =
                    ["version_major", "version_minor", "version_patch", "module_id", "max_pcrs", "locked_pcrs", "digest"];
                fixed_map(&mut d, &KEYS, |i, d| {
                    match i {
                        0 => v.version_major = d.u16()?,
                        1 => v.version_minor = d.u16()?,
                        2 => v.version_patch = d.u16()?,
                        3 => v.module_id = d.tstr_max(MODULE_ID_MAX)?,
                        4 => v.max_pcrs = d.u16()?,
                        5 => {
                            let n = d.array_max(LOCKED_PCRS_MAX)?;
                            for _ in 0..n {
                                let idx = d.uint()?;
                                if idx >= 64 {
                                    return Err(Error::TooLarge);
                                }
                                if v.locked_pcrs & (1 << idx) != 0 {
                                    return Err(Error::Shape);
                                }
                                v.locked_pcrs |= 1 << idx;
                            }
                        }
                        _ => {
                            v.digest = match d.tstr_max(16)? {
                                "SHA256" => Digest::Sha256,
                                "SHA384" => Digest::Sha384,
                                "SHA512" => Digest::Sha512,
                                _ => return Err(Error::Shape),
                            }
                        }
                    }
                    Ok(())
                })?;
                Response::DescribeNsm(v)
            }
            _ => return Err(Error::Shape),
        }
    };
    d.finish()?;
    Ok(r)
}

#[cfg(test)]
mod tests;
