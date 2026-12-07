//! What the client checks before it opens a gate session (README.md section 10).
//!
//! `document_stage` checks one AWS Nitro attestation document: the COSE_Sign1 envelope and the
//! payload schema (checks B1-B10), then the certificate chain to the pinned root and the ES384
//! signature (C1-C5). Each check has a name and a failure code
//! (stages B and C). `gate_key` is the gate's acceptance path: the auditor-signed record of PCR0-2, the
//! document, then the nonce, the timestamp, the PCRs and the public key. Fail-closed: the first
//! failing check ends verification, and only `gate_key`'s result is used to set up HPKE.

use crate::cbor::{self, Mode, TextMap, Value};
use crate::record;
use crate::roots::Anchor;
use crate::x509;
use p384::ecdsa::signature::Verifier;
use sha2::{Digest, Sha256};

pub const MAX_DOC: usize = 20_480;
pub const MAX_PAYLOAD: usize = 16_384;
pub const ES384_PROTECTED: [u8; 4] = [0xa1, 0x01, 0x38, 0x22]; // {1: -35}
pub const QEMU_PROTECTED: [u8; 3] = [0xa1, 0x01, 0x20]; // {1: -1}, QEMU virtio-nsm
pub const DOC_KEYS: &[&str] = &["module_id", "digest", "timestamp", "pcrs", "certificate", "cabundle", "public_key", "user_data", "nonce"];
pub const TIMESTAMP_PAST_MS: u64 = 5 * 60 * 1000;
pub const TIMESTAMP_FUTURE_MS: u64 = 60 * 1000;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Status {
    PASS,
    FAIL,
    INFO,
    WARN,
}

#[derive(Clone, Debug)]
pub struct Check {
    pub id: &'static str,
    pub name: &'static str,
    pub status: Status,
    pub detail: String,
}

#[derive(Clone, Debug)]
pub struct Failure {
    pub code: &'static str,
    pub step: &'static str,
    pub detail: String,
}

pub fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

struct Run {
    checks: Vec<Check>,
}

type Step<T> = Result<T, Failure>;

impl Run {
    fn pass(&mut self, id: &'static str, name: &'static str, detail: impl Into<String>) {
        self.checks.push(Check { id, name, status: Status::PASS, detail: detail.into() });
    }
    fn info(&mut self, id: &'static str, name: &'static str, detail: impl Into<String>) {
        self.checks.push(Check { id, name, status: Status::INFO, detail: detail.into() });
    }
    fn warn(&mut self, id: &'static str, name: &'static str, detail: impl Into<String>) {
        self.checks.push(Check { id, name, status: Status::WARN, detail: detail.into() });
    }
    fn fail<T>(&mut self, id: &'static str, name: &'static str, code: &'static str, detail: impl Into<String>) -> Step<T> {
        let detail = detail.into();
        self.checks.push(Check { id, name, status: Status::FAIL, detail: format!("{code}: {detail}") });
        Err(Failure { code, step: id, detail })
    }
    /// Run `f`; on Err(detail) fail with `code`.
    fn check<T>(&mut self, id: &'static str, name: &'static str, code: &'static str, r: Result<T, String>, ok: impl FnOnce(&T) -> String) -> Step<T> {
        match r {
            Ok(v) => {
                let d = ok(&v);
                self.pass(id, name, d);
                Ok(v)
            }
            Err(e) => self.fail(id, name, code, e),
        }
    }
}

struct Doc {
    module_id: String,
    digest: String,
    timestamp: u64,
    pcrs: Vec<(u64, Vec<u8>)>,
    certificate: Vec<u8>,
    cabundle: Vec<Vec<u8>>,
    public_key: Vec<u8>,
    user_data: Vec<u8>,
    nonce: Vec<u8>,
}

impl Doc {
    fn pcr(&self, i: u64) -> Option<&[u8]> {
        self.pcrs.iter().find(|(k, _)| *k == i).map(|(_, v)| v.as_slice())
    }
}

pub fn module_id_ok(s: &str) -> bool {
    let b = s.as_bytes();
    let lh = |c: &u8| c.is_ascii_digit() || (b'a'..=b'f').contains(c);
    b.len() == 2 + 17 + 4 + 16 && b.starts_with(b"i-") && b[2..19].iter().all(lh) && &b[19..23] == b"-enc" && b[23..].iter().all(lh)
}

pub fn sig_structure(protected: &[u8], payload: &[u8]) -> Vec<u8> {
    cbor::encode_ordered(&Value::Array(vec![
        Value::Text("Signature1".into()),
        Value::Bytes(protected.to_vec()),
        Value::Bytes(vec![]),
        Value::Bytes(payload.to_vec()),
    ]))
}

fn all_zero(b: &[u8]) -> bool {
    b.iter().all(|x| *x == 0)
}

/// Stages B and C: the COSE_Sign1 envelope, the payload schema, the chain to `anchor` and the
/// signature. The optional fields public_key, user_data and nonce may be null or empty here, and
/// any set of PCR indices passes; `gate_key` checks those fields and the PCRs it needs. `now_ms`
/// is the verifier's time; None (diagnostics on archived documents only, never for acceptance)
/// checks validity at the document timestamp alone. A `dev-unsigned` build also passes QEMU's
/// unsigned document (zero signature and zero certificates) with a loud warning.
fn document_stage(r: &mut Run, doc_bytes: &[u8], anchor: &Anchor, now_ms: Option<u64>) -> Step<Doc> {
    // ---- B: COSE_Sign1 and the document schema ------------------------------------------
    let cose = r.check(
        "B1",
        "COSE_Sign1 structure",
        "E_COSE",
        (|| {
            if doc_bytes.len() > MAX_DOC {
                return Err(format!("document {} bytes > {MAX_DOC}", doc_bytes.len()));
            }
            let v = cbor::decode(doc_bytes, Mode::Strict).map_err(|e| format!("not well-formed strict CBOR: {e}"))?;
            let (tagged, inner) = match v {
                Value::Tag(18, inner) => (true, *inner),
                Value::Tag(t, _) => return Err(format!("tag {t}, only 18 (COSE_Sign1) allowed")),
                other => (false, other),
            };
            let a = inner.as_array().ok_or("not an array")?;
            if a.len() != 4 {
                return Err(format!("array of {}, expected 4", a.len()));
            }
            let prot = a[0].as_bytes().ok_or("protected header is not a bstr")?.to_vec();
            let unprot = a[1].as_map().ok_or("unprotected header is not a map")?.clone();
            let payload = a[2].as_bytes().ok_or("payload is not a bstr (detached payloads not allowed)")?.to_vec();
            let sig = a[3].as_bytes().ok_or("signature is not a bstr")?.to_vec();
            Ok((tagged, prot, unprot, payload, sig))
        })(),
        |c| format!("{} COSE_Sign1, {} B payload, {} B signature", if c.0 { "tagged (18)" } else { "untagged" }, c.3.len(), c.4.len()),
    )?;
    let (_tagged, protected, unprotected, payload, signature) = cose;
    let unsigned_candidate = cfg!(feature = "dev-unsigned") && all_zero(&signature) && (signature.len() == 64 || signature.len() == 96);

    if !unprotected.is_empty() {
        return r.fail("B2", "COSE headers", "E_COSE_HEADER", "unprotected header is not empty");
    }
    if protected == ES384_PROTECTED {
        r.pass("B2", "COSE headers", "protected = {1: -35} (ES384), unprotected = {}");
    } else if unsigned_candidate && protected == QEMU_PROTECTED {
        r.warn("B2", "COSE headers", "DEV-UNSIGNED: protected = {1: -1} (QEMU virtio-nsm, unsigned)");
    } else {
        return r.fail("B2", "COSE headers", "E_COSE_HEADER", format!("protected header {} is not exactly {{1: -35}}", hex(&protected)));
    }
    if payload.len() > MAX_PAYLOAD {
        return r.fail("B3", "COSE sizes", "E_COSE", format!("payload {} B > {MAX_PAYLOAD}", payload.len()));
    }
    if signature.len() != 96 && !(unsigned_candidate && signature.len() == 64) {
        return r.fail("B3", "COSE sizes", "E_COSE", format!("signature {} B, expected 96 (r || s)", signature.len()));
    }
    r.pass("B3", "COSE sizes", format!("payload {} B <= {MAX_PAYLOAD}, signature {} B", payload.len(), signature.len()));

    let pv = r.check(
        "B4",
        "payload CBOR",
        "E_DOC_CBOR",
        (|| {
            let v = cbor::decode_nsm_payload(&payload).map_err(|e| format!("not well-formed strict CBOR: {e}"))?;
            if v.as_map().is_none() {
                return Err("payload is not a map".into());
            }
            TextMap::new(&v)?;
            if contains_tag(&v) {
                return Err("payload contains a tag".into());
            }
            Ok(v)
        })(),
        |_| "strict CBOR map with text keys, no tags, no duplicates, no trailing bytes".into(),
    )?;
    let pm = TextMap::new(&pv).unwrap();
    if pm.get("nitrotpm_pcrs").is_some() {
        return r.fail("B5", "not a NitroTPM document", "E_DOC_NITROTPM", "payload carries nitrotpm_pcrs (EC2 instance attestation, not a classic enclave)");
    }
    r.pass("B5", "not a NitroTPM document", "no nitrotpm_pcrs key");
    r.check("B6", "payload key set", "E_DOC_KEYS", pm.require_keys(DOC_KEYS), |_| format!("exactly {DOC_KEYS:?}"))?;
    let doc = r.check(
        "B7",
        "payload field types",
        "E_DOC_FIELD",
        (|| {
            let module_id = pm.text("module_id")?.to_string();
            let digest = pm.text("digest")?.to_string();
            let timestamp = pm.uint("timestamp")?;
            let pcr_map = pm.get("pcrs").and_then(|v| v.as_map()).ok_or("pcrs: expected map")?;
            let mut pcrs = Vec::new();
            for (k, v) in pcr_map {
                let i = k.as_uint().ok_or("pcrs: key is not a uint")?;
                let b = v.as_bytes().ok_or("pcrs: value is not a bstr")?;
                pcrs.push((i, b.to_vec()));
            }
            let certificate = pm.bytes("certificate")?.to_vec();
            if certificate.is_empty() || certificate.len() > 1024 {
                return Err("certificate: bstr .size (1..1024) required".into());
            }
            let mut cabundle = Vec::new();
            for c in pm.array("cabundle")? {
                let b = c.as_bytes().ok_or("cabundle: entries must be bstr")?;
                if b.is_empty() || b.len() > 1024 {
                    return Err("cabundle: entries must be bstr .size (1..1024)".into());
                }
                cabundle.push(b.to_vec());
            }
            if cabundle.is_empty() || cabundle.len() > x509::MAX_CABUNDLE {
                return Err(format!("cabundle has {} entries, 1..={} allowed", cabundle.len(), x509::MAX_CABUNDLE));
            }
            // AWS schema: optional user fields are bstr .size (0..1024) (null when absent).
            let opt = |k: &str| -> Result<Option<Vec<u8>>, String> {
                match pm.get(k) {
                    Some(Value::Bytes(b)) if b.len() <= 1024 => Ok(Some(b.clone())),
                    Some(Value::Null) => Ok(None),
                    _ => Err(format!("{k}: expected bstr .size (0..1024) or null")),
                }
            };
            let (public_key, user_data, nonce) = (opt("public_key")?, opt("user_data")?, opt("nonce")?);
            let (public_key, user_data, nonce) = (public_key.unwrap_or_default(), user_data.unwrap_or_default(), nonce.unwrap_or_default());
            Ok(Doc { module_id, digest, timestamp, pcrs, certificate, cabundle, public_key, user_data, nonce })
        })(),
        |_| "DIAGNOSTIC: types and sizes per the AWS NSM schema (optional fields may be null)".into(),
    )?;
    if !module_id_ok(&doc.module_id) {
        return r.fail("B8", "module_id format", "E_DOC_MODULE_ID", format!("{:?} is not i-<17 hex>-enc<16 hex>", doc.module_id));
    }
    r.pass("B8", "module_id format", "i-<17 hex>-enc<16 hex> (classic enclave)");
    if doc.digest != "SHA384" {
        return r.fail("B9", "digest", "E_DOC_DIGEST", format!("digest {:?}, expected \"SHA384\"", doc.digest));
    }
    r.pass("B9", "digest", "SHA384");
    {
        let mut idx: Vec<u64> = doc.pcrs.iter().map(|(i, _)| *i).collect();
        idx.sort_unstable();
        if let Some((i, v)) = doc.pcrs.iter().find(|(_, v)| v.len() != 48) {
            return r.fail("B10", "PCR index set", "E_DOC_PCR_SET", format!("PCR{i} is {} B, expected 48", v.len()));
        }
        r.info("B10", "PCR index set", format!("DIAGNOSTIC: indices {idx:?}, 48 B each"));
    }

    // ---- C: chain to the pinned root and the signature ----------------------------------
    if unsigned_candidate {
        if !(all_zero(&doc.certificate) && doc.cabundle.len() == 1 && all_zero(&doc.cabundle[0])) {
            return r.fail("C0", "unsigned document shape", "E_SIGNATURE", "zero signature on a document that carries a certificate");
        }
        eprintln!("\n!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!");
        eprintln!("!!! DEV-UNSIGNED: accepting an UNSIGNED document (QEMU emulated NSM). NOTHING is attested.  !!!");
        eprintln!("!!! The signature, the certificate chain and the AWS root were NOT checked.               !!!");
        eprintln!("!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!\n");
        for (id, name) in [("C1", "cabundle root"), ("C2", "certificates parse"), ("C3", "chain"), ("C4", "validity"), ("C5", "ES384 signature")] {
            r.warn(id, name, "DEV-UNSIGNED: NOT CHECKED (zero signature, zero certificate: QEMU virtio-nsm document)");
        }
    } else {
        if doc.cabundle[0] != anchor.der() {
            return r.fail("C1", "cabundle root", "E_CHAIN_ROOT", "cabundle[0] is not byte-identical to the pinned root");
        }
        r.pass("C1", "cabundle root", format!("cabundle[0] == pinned root ({})", anchor.label));
        let mut chain = Vec::new();
        let mut all: Vec<&Vec<u8>> = vec![&doc.certificate];
        all.extend(doc.cabundle.iter().rev());
        for (n, der) in all.iter().enumerate() {
            match x509::parse(der) {
                Ok(c) => chain.push(c),
                Err(e) => return r.fail("C2", "certificates parse", "E_CERT_PARSE", format!("certificate {n} (0 = leaf): {e}")),
            }
        }
        r.pass("C2", "certificates parse", format!("{} certificates: v3, ecdsa-with-SHA384, P-384 keys", chain.len()));
        r.check("C3", "chain", "E_CHAIN", x509::check_chain(&chain), |_| {
            format!("[{}]: names chain, signatures verify, CA/keyUsage/pathLen ok", chain.iter().map(|c| c.subject_cn.clone()).collect::<Vec<_>>().join(" <- "))
        })?;
        r.check(
            "C4",
            "validity",
            "E_CERT_VALIDITY",
            match now_ms {
                Some(n) => x509::check_validity(&chain, &[("document timestamp", doc.timestamp), ("verifier time", n)]),
                None => x509::check_validity(&chain, &[("document timestamp", doc.timestamp)]),
            },
            |_| if now_ms.is_some() { "every certificate valid at the document timestamp and at the verifier's time".into() } else { "DIAGNOSTIC: every certificate valid at the document timestamp".into() },
        )?;
        let sig = p384::ecdsa::Signature::from_slice(&signature);
        let ok = match sig {
            Ok(s) => chain[0].key.verify(&sig_structure(&protected, &payload), &s).is_ok(),
            Err(_) => false,
        };
        if !ok {
            return r.fail("C5", "ES384 signature", "E_SIGNATURE", "signature over Sig_structure does not verify with the leaf key");
        }
        r.pass("C5", "ES384 signature", "Sig_structure [\"Signature1\", protected, h'', payload] verifies with the leaf key");
    }
    Ok(doc)
}

/// The checks `diagnose_document` ran, and what the document carries if all of them passed.
pub struct DocumentDiagnosis {
    pub checks: Vec<Check>,
    pub result: Result<DiagnosedDoc, Failure>,
}

pub struct DiagnosedDoc {
    pub module_id: String,
    pub timestamp_ms: u64,
    pub pcrs: Vec<(u64, Vec<u8>)>,
    pub cabundle_len: usize,
    pub public_key_len: usize,
    pub user_data_len: usize,
    pub nonce_len: usize,
}

/// DIAGNOSTICS ONLY (never an acceptance path): run stages B and C on a bare NSM document at
/// its own timestamp. Used to check the parser and the path rules against archived real AWS
/// documents whose certificates have since expired.
pub fn diagnose_document(doc_bytes: &[u8], anchor: &Anchor) -> DocumentDiagnosis {
    let mut r = Run { checks: Vec::new() };
    let res = document_stage(&mut r, doc_bytes, anchor, None).map(|d| DiagnosedDoc {
        module_id: d.module_id.clone(),
        timestamp_ms: d.timestamp,
        pcrs: d.pcrs.clone(),
        cabundle_len: d.cabundle.len(),
        public_key_len: d.public_key.len(),
        user_data_len: d.user_data.len(),
        nonce_len: d.nonce.len(),
    });
    DocumentDiagnosis { checks: r.checks, result: res }
}

fn contains_tag(v: &Value) -> bool {
    match v {
        Value::Tag(..) => true,
        Value::Array(a) => a.iter().any(contains_tag),
        Value::Map(m) => m.iter().any(|(k, v)| contains_tag(k) || contains_tag(v)),
        _ => false,
    }
}

pub fn sha256(b: &[u8]) -> [u8; 32] {
    Sha256::digest(b).into()
}

/// Verify a v3 DOC and an auditor's signed gate release record before HPKE setup (README.md section 10).
/// Returns the gate's public key from the DOC. A `test-hooks` build anchors on the test CA's root
/// in place of AWS Nitro Root-G1.
pub fn gate_key(
    doc: &[u8], nonce: &[u8; 32], now_ms: u64, record: &[u8], auditor: &[u8; 32],
) -> Result<p256::PublicKey, String> {
    if doc.len() > 12288 { return Err("oversize DOC".into()); }
    let env = record::parse_envelope(record)?;
    if &env.key != auditor || !record::verify_envelope(&env, record::GATE_RELEASE_LABEL) {
        return Err("invalid gate release record signature".into());
    }
    let body = cbor::decode(&env.body, Mode::Canonical).map_err(|e| e.to_string())?;
    let m = TextMap::new(&body)?;
    m.require_keys(&["pcr0", "pcr1", "pcr2"])?;
    #[cfg(not(feature = "test-hooks"))]
    let anchor = Anchor::aws_root_g1()?;
    #[cfg(feature = "test-hooks")]
    let anchor = Anchor::test_only(include_bytes!("../test-vectors/test-ca/root.der"));
    let mut run = Run { checks: Vec::new() };
    let d = document_stage(&mut run, doc, &anchor, Some(now_ms)).map_err(|e| e.detail)?;
    if d.nonce != nonce || !d.user_data.is_empty() || d.timestamp.saturating_add(TIMESTAMP_PAST_MS) < now_ms
        || d.timestamp > now_ms.saturating_add(TIMESTAMP_FUTURE_MS) {
        return Err("gate DOC has unexpected nonce, user data or timestamp".into());
    }
    for (i, k) in ["pcr0", "pcr1", "pcr2"].iter().enumerate() {
        let expected = m.bytes_n::<48>(k)?;
        if all_zero(&expected) || d.pcr(i as u64) != Some(&expected) {
            return Err(format!("gate DOC {k} differs from release or is zero"));
        }
    }
    if d.pcr(8).is_some_and(|p| !all_zero(p)) { return Err("gate DOC PCR8 is nonzero".into()); }
    crate::hpke::deserialize_pk(&d.public_key).map_err(|_| "invalid gate SEC1 public key".into())
}
