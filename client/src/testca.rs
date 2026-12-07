//! TEST-ONLY certificate authority (feature `test-ca`).
//!
//! Mimics the shape of the AWS Nitro attestation PKI (root -> regional -> zonal -> instance ->
//! leaf, all P-384, ecdsa-with-SHA384) with clearly-labelled TEST subjects, encodes COSE_Sign1
//! documents and signs release record envelopes. Keys are derived deterministically from labels
//! and ECDSA is RFC 6979, so the certificates are reproducible byte for byte; the root is
//! committed as test-vectors/test-ca/root.der, which a `test-hooks` build pins in place of the
//! AWS root. Used by examples/gate-test-nsm.rs and tests/gate_key.rs. Never compiled into a
//! release build.

use crate::cbor::{self, Value};
use crate::record;
use p384::ecdsa::signature::Signer;
use p384::ecdsa::{Signature, SigningKey};
use sha2::{Digest, Sha256, Sha384};

// ---- deterministic keys ---------------------------------------------------------------------

pub fn p384_key(label: &str) -> SigningKey {
    for ctr in 0u32.. {
        let mut h = Sha384::new();
        h.update(b"zdr-test-ca/p384/");
        h.update(label.as_bytes());
        h.update(ctr.to_be_bytes());
        if let Ok(k) = SigningKey::from_slice(&h.finalize()) {
            return k;
        }
    }
    unreachable!()
}

pub fn ed_key(label: &str) -> ed25519_dalek::SigningKey {
    let seed: [u8; 32] = Sha256::digest(format!("zdr-test/ed25519/{label}").as_bytes()).into();
    ed25519_dalek::SigningKey::from_bytes(&seed)
}

pub fn label32(label: &str) -> [u8; 32] {
    Sha256::digest(format!("zdr-test/{label}").as_bytes()).into()
}

// ---- DER ------------------------------------------------------------------------------------

fn tlv(tag: u8, content: &[u8]) -> Vec<u8> {
    let mut out = vec![tag];
    let n = content.len();
    if n < 0x80 {
        out.push(n as u8);
    } else if n <= 0xff {
        out.extend_from_slice(&[0x81, n as u8]);
    } else if n <= 0xffff {
        out.extend_from_slice(&[0x82, (n >> 8) as u8, n as u8]);
    } else {
        out.extend_from_slice(&[0x83, (n >> 16) as u8, (n >> 8) as u8, n as u8]);
    }
    out.extend_from_slice(content);
    out
}

fn seq(items: &[Vec<u8>]) -> Vec<u8> {
    tlv(0x30, &items.concat())
}

fn set(items: &[Vec<u8>]) -> Vec<u8> {
    tlv(0x31, &items.concat())
}

fn uint(bytes: &[u8]) -> Vec<u8> {
    let mut b: Vec<u8> = bytes.iter().skip_while(|x| **x == 0).cloned().collect();
    if b.is_empty() {
        b.push(0);
    }
    if b[0] & 0x80 != 0 {
        b.insert(0, 0);
    }
    tlv(0x02, &b)
}

const OID_ECDSA_SHA384: &[u8] = &[0x06, 0x08, 0x2a, 0x86, 0x48, 0xce, 0x3d, 0x04, 0x03, 0x03];
const OID_ECDSA_SHA256: &[u8] = &[0x06, 0x08, 0x2a, 0x86, 0x48, 0xce, 0x3d, 0x04, 0x03, 0x02];
const OID_EC_PUBKEY: &[u8] = &[0x06, 0x07, 0x2a, 0x86, 0x48, 0xce, 0x3d, 0x02, 0x01];
const OID_SECP384R1: &[u8] = &[0x06, 0x05, 0x2b, 0x81, 0x04, 0x00, 0x22];
const OID_C: &[u8] = &[0x06, 0x03, 0x55, 0x04, 0x06];
const OID_O: &[u8] = &[0x06, 0x03, 0x55, 0x04, 0x0a];
const OID_OU: &[u8] = &[0x06, 0x03, 0x55, 0x04, 0x0b];
const OID_CN: &[u8] = &[0x06, 0x03, 0x55, 0x04, 0x03];
const OID_BC: &[u8] = &[0x06, 0x03, 0x55, 0x1d, 0x13];
const OID_KU: &[u8] = &[0x06, 0x03, 0x55, 0x1d, 0x0f];
const OID_SKI: &[u8] = &[0x06, 0x03, 0x55, 0x1d, 0x0e];
const OID_AKI: &[u8] = &[0x06, 0x03, 0x55, 0x1d, 0x23];
/// A private-arc OID used for the "unknown critical extension" negative vector.
const OID_UNKNOWN: &[u8] = &[0x06, 0x05, 0x2b, 0x06, 0x01, 0x04, 0x01];

pub const KU_DIGITAL_SIGNATURE: u8 = 0x80;
pub const KU_KEY_CERT_SIGN: u8 = 0x04;
pub const KU_CRL_SIGN: u8 = 0x02;

fn name(cn: &str) -> Vec<u8> {
    let atv = |oid: &[u8], tag: u8, v: &str| set(&[seq(&[oid.to_vec(), tlv(tag, v.as_bytes())])]);
    seq(&[atv(OID_C, 0x13, "US"), atv(OID_O, 0x0c, "TEST-ONLY zdr-poc"), atv(OID_OU, 0x0c, "TEST"), atv(OID_CN, 0x0c, cn)])
}

fn civil(t: i64) -> (i64, u32, u32, u32, u32, u32) {
    let days = t.div_euclid(86_400);
    let secs = t.rem_euclid(86_400) as u32;
    let z = days + 719_468;
    let era = z.div_euclid(146_097);
    let doe = z.rem_euclid(146_097);
    let yoe = (doe - doe / 1460 + doe / 36_524 - doe / 146_096) / 365;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let d = (doy - (153 * mp + 2) / 5 + 1) as u32;
    let m = if mp < 10 { mp + 3 } else { mp - 9 } as u32;
    let y = yoe + era * 400 + if m <= 2 { 1 } else { 0 };
    (y, m, d, secs / 3600, (secs / 60) % 60, secs % 60)
}

fn time(t: i64) -> Vec<u8> {
    let (y, mo, d, h, mi, s) = civil(t);
    if (1950..2050).contains(&y) {
        tlv(0x17, format!("{:02}{mo:02}{d:02}{h:02}{mi:02}{s:02}Z", y % 100).as_bytes())
    } else {
        tlv(0x18, format!("{y:04}{mo:02}{d:02}{h:02}{mi:02}{s:02}Z").as_bytes())
    }
}

fn spki384(k: &SigningKey) -> Vec<u8> {
    let pt = k.verifying_key().to_encoded_point(false);
    let mut bits = vec![0u8];
    bits.extend_from_slice(pt.as_bytes());
    seq(&[seq(&[OID_EC_PUBKEY.to_vec(), OID_SECP384R1.to_vec()]), tlv(0x03, &bits)])
}

fn ski(k: &SigningKey) -> Vec<u8> {
    Sha256::digest(k.verifying_key().to_encoded_point(false).as_bytes())[..20].to_vec()
}

fn ext(oid: &[u8], critical: bool, value: Vec<u8>) -> Vec<u8> {
    let mut items = vec![oid.to_vec()];
    if critical {
        items.push(vec![0x01, 0x01, 0xff]);
    }
    items.push(tlv(0x04, &value));
    seq(&items)
}

fn bit_string_byte(b: u8) -> Vec<u8> {
    let unused = if b == 0 { 0 } else { b.trailing_zeros() as u8 };
    tlv(0x03, &[unused, b])
}

#[derive(Clone, Debug)]
pub struct CertParams {
    pub cn: String,
    pub serial: Vec<u8>,
    pub not_before: i64,
    pub not_after: i64,
    /// None: no basicConstraints extension.
    pub ca: Option<bool>,
    pub path_len: Option<u8>,
    pub key_usage: Option<u8>,
    pub unknown_critical_ext: bool,
    pub sign_with_sha256: bool,
}

/// Build a certificate for `subject_key`, issued by (`issuer_cn`, `issuer_key`).
pub fn cert(p: &CertParams, subject_key: &SigningKey, issuer_cn: &str, issuer_key: &SigningKey) -> Vec<u8> {
    let alg_oid = if p.sign_with_sha256 { OID_ECDSA_SHA256 } else { OID_ECDSA_SHA384 };
    let alg = seq(&[alg_oid.to_vec()]);
    let mut exts = Vec::new();
    if let Some(ca) = p.ca {
        let mut bc = Vec::new();
        if ca {
            bc.push(vec![0x01, 0x01, 0xff]);
            if let Some(pl) = p.path_len {
                bc.push(uint(&[pl]));
            }
        }
        exts.push(ext(OID_BC, true, seq(&bc)));
    }
    if let Some(ku) = p.key_usage {
        exts.push(ext(OID_KU, true, bit_string_byte(ku)));
    }
    exts.push(ext(OID_SKI, false, tlv(0x04, &ski(subject_key))));
    exts.push(ext(OID_AKI, false, seq(&[tlv(0x80, &ski(issuer_key))])));
    if p.unknown_critical_ext {
        exts.push(ext(OID_UNKNOWN, true, vec![0x05, 0x00]));
    }
    let tbs = seq(&[
        tlv(0xa0, &uint(&[2])),
        uint(&p.serial),
        alg.clone(),
        name(issuer_cn),
        seq(&[time(p.not_before), time(p.not_after)]),
        name(&p.cn),
        spki384(subject_key),
        tlv(0xa3, &seq(&exts)),
    ]);
    let sig_der = if p.sign_with_sha256 {
        // ecdsa-with-SHA256 over P-384: only to exercise the algorithm check.
        let d = Sha256::digest(&tbs);
        let s: Signature = p384::ecdsa::signature::hazmat::PrehashSigner::sign_prehash(issuer_key, &d).unwrap();
        s.to_der().as_bytes().to_vec()
    } else {
        let s: Signature = issuer_key.sign(&tbs);
        s.to_der().as_bytes().to_vec()
    };
    let mut bits = vec![0u8];
    bits.extend_from_slice(&sig_der);
    seq(&[tbs, alg, tlv(0x03, &bits)])
}

pub const ROOT_CN: &str = "TEST-ONLY.aws.nitro-enclaves";
pub const CNS: [&str; 5] = [
    ROOT_CN,
    "TEST-ONLY.us-east-1.aws.nitro-enclaves",
    "TEST-ONLY.zonal.us-east-1.aws.nitro-enclaves",
    "i-0123456789abcdef0.TEST-ONLY.us-east-1.aws.nitro-enclaves",
    "i-0123456789abcdef0-enc0123456789abcdef.TEST-ONLY.us-east-1.aws",
];

pub fn level_key(level: usize) -> SigningKey {
    p384_key(["root", "regional", "zonal", "instance", "leaf"][level])
}

/// Default parameters of chain level `level` (0 root .. 4 leaf) around time `t` (seconds).
pub fn default_params(level: usize, t: i64) -> CertParams {
    let (nb, na, ca, pl, ku) = match level {
        0 => (1_572_269_285, 2_518_954_085, Some(true), None, KU_DIGITAL_SIGNATURE | KU_KEY_CERT_SIGN | KU_CRL_SIGN), // 2019-10-28 .. 2049-10-28
        // Lifetimes and key usages as observed on real AWS chains:
        // regional ~481 h, zonal ~134 h, instance 24 h (keyCertSign without digitalSignature), leaf 3 h.
        1 => (t - 240 * 3600, t + 241 * 3600, Some(true), Some(2), KU_DIGITAL_SIGNATURE | KU_KEY_CERT_SIGN | KU_CRL_SIGN),
        2 => (t - 72 * 3600, t + 62 * 3600, Some(true), Some(1), KU_DIGITAL_SIGNATURE | KU_KEY_CERT_SIGN | KU_CRL_SIGN),
        3 => (t - 6 * 3600, t + 18 * 3600, Some(true), Some(0), KU_KEY_CERT_SIGN | KU_CRL_SIGN),
        _ => (t - 3600, t + 2 * 3600, Some(false), None, KU_DIGITAL_SIGNATURE),
    };
    CertParams {
        cn: CNS[level].to_string(),
        serial: label32(&format!("serial/{level}"))[..16].to_vec(),
        not_before: nb,
        not_after: na,
        ca,
        path_len: pl,
        key_usage: Some(ku),
        unknown_critical_ext: false,
        sign_with_sha256: false,
    }
}

/// The test root certificate (independent of time).
pub fn root_der() -> Vec<u8> {
    let k = level_key(0);
    cert(&default_params(0, 0), &k, ROOT_CN, &k)
}

pub struct Chain {
    /// cabundle order: [root, regional, zonal, instance].
    pub cabundle: Vec<Vec<u8>>,
    pub leaf: Vec<u8>,
    pub leaf_key: SigningKey,
}

pub fn chain(t: i64, tweak: &dyn Fn(usize, &mut CertParams)) -> Chain {
    let mut ders = Vec::new();
    for level in 0..5 {
        let mut p = default_params(level, t);
        tweak(level, &mut p);
        let k = level_key(level);
        let (icn, ik) = if level == 0 { (ROOT_CN.to_string(), level_key(0)) } else { (CNS[level - 1].to_string(), level_key(level - 1)) };
        ders.push(cert(&p, &k, &icn, &ik));
    }
    let leaf = ders.pop().unwrap();
    Chain { cabundle: ders, leaf, leaf_key: level_key(4) }
}

// ---- signed records and documents ---------------------------------------------------------

pub fn sign_envelope(k: &ed25519_dalek::SigningKey, label: &[u8], body: &[u8]) -> Vec<u8> {
    let mut msg = label.to_vec();
    msg.extend_from_slice(body);
    let sig = k.sign(&msg).to_bytes();
    record::envelope_bytes(&k.verifying_key().to_bytes(), &sig, body)
}

pub struct CoseParts {
    pub tagged: bool,
    pub protected: Vec<u8>,
    pub unprotected: Vec<(Value, Value)>,
    pub payload: Vec<u8>,
    pub signature: Vec<u8>,
}

pub fn cose_bytes(c: &CoseParts) -> Vec<u8> {
    let arr = Value::Array(vec![
        Value::Bytes(c.protected.clone()),
        Value::Map(c.unprotected.clone()),
        Value::Bytes(c.payload.clone()),
        Value::Bytes(c.signature.clone()),
    ]);
    let v = if c.tagged { Value::Tag(18, Box::new(arr)) } else { arr };
    cbor::encode_ordered(&v)
}
