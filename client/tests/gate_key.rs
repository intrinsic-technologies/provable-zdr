//! `verify::gate_key` (README.md section 10) on documents and records built with the test CA.
//! Requires the `test-hooks` feature, which makes `gate_key` pin the test CA's root:
//!   cargo test --features test-hooks --test gate_key
//!
//! Every rejected case names the check that must reject it. For a document check that is the
//! failure code and step of `verify::diagnose_document` (B1-B10 and C1-C5), and `gate_key` must fail with the same detail. For a check of the record
//! or one of `gate_key`'s own checks it is the error text.

use p384::ecdsa::signature::Signer;
use p384::ecdsa::Signature;
use zdr_client::cbor::{self, Value};
use zdr_client::roots::Anchor;
use zdr_client::testca::{self, CertParams, CoseParts};
use zdr_client::{hpke, record, verify};

const ROOT: &[u8] = include_bytes!("../test-vectors/test-ca/root.der");
/// The verifier's time: 2026-11-20T12:00:00Z.
const NOW_MS: u64 = 1_795_176_000_000;
const NOW_S: i64 = (NOW_MS / 1000) as i64;
const NONCE: [u8; 32] = [0x5a; 32];
const MODULE_ID: &str = "i-0123456789abcdef0-enc0123456789abcdef";

fn pin(i: u8) -> Vec<u8> {
    vec![0x11 * (i + 1); 48]
}

fn point() -> [u8; 65] {
    hpke::serialize_pk(&hpke::derive_key_pair(b"gate_key test recipient").unwrap().public_key())
}

type Hook<'a, T> = Option<Box<dyn Fn(&mut T) + 'a>>;

/// What to change in the well-formed document, at the named stage of its construction.
#[derive(Default)]
struct Doc<'a> {
    /// Offset of the document timestamp from the verifier's time, in ms.
    timestamp_offset_ms: i64,
    chain: Option<Box<dyn Fn(usize, &mut CertParams) + 'a>>,
    /// (cabundle, leaf certificate)
    certs: Option<Box<dyn Fn(&mut Vec<Vec<u8>>, &mut Vec<u8>) + 'a>>,
    pcrs: Hook<'a, Vec<(u64, Vec<u8>)>>,
    payload: Hook<'a, Vec<(Value, Value)>>,
    /// After signing.
    cose: Hook<'a, CoseParts>,
    /// The encoded document.
    bytes: Hook<'a, Vec<u8>>,
}

fn set(e: &mut [(Value, Value)], k: &str, v: Value) {
    e.iter_mut().find(|(kk, _)| kk.as_text() == Some(k)).unwrap().1 = v;
}

impl Doc<'_> {
    fn build(&self) -> Vec<u8> {
        let no_tweak = |_: usize, _: &mut CertParams| {};
        let ch = testca::chain(NOW_S, self.chain.as_deref().unwrap_or(&no_tweak));
        let (mut cabundle, mut leaf) = (ch.cabundle.clone(), ch.leaf.clone());
        if let Some(f) = &self.certs {
            f(&mut cabundle, &mut leaf);
        }
        // PCR0-2 as the record pins them, 3 and 4 as a parent would set them, 8 zero (unsigned EIF).
        let mut pcrs: Vec<(u64, Vec<u8>)> = vec![(0, pin(0)), (1, pin(1)), (2, pin(2)), (3, vec![0xa3; 48]), (4, vec![0xa4; 48]), (8, vec![0; 48])];
        if let Some(f) = &self.pcrs {
            f(&mut pcrs);
        }
        let mut entries: Vec<(Value, Value)> = vec![
            (cbor::text("module_id"), cbor::text(MODULE_ID)),
            (cbor::text("digest"), cbor::text("SHA384")),
            (cbor::text("timestamp"), Value::Uint((NOW_MS as i64 + self.timestamp_offset_ms) as u64)),
            (cbor::text("pcrs"), Value::Map(pcrs.into_iter().map(|(i, v)| (Value::Uint(i), Value::Bytes(v))).collect())),
            (cbor::text("certificate"), Value::Bytes(leaf)),
            (cbor::text("cabundle"), Value::Array(cabundle.into_iter().map(Value::Bytes).collect())),
            (cbor::text("public_key"), Value::Bytes(point().to_vec())),
            (cbor::text("user_data"), Value::Null),
            (cbor::text("nonce"), Value::Bytes(NONCE.to_vec())),
        ];
        if let Some(f) = &self.payload {
            f(&mut entries);
        }
        let payload = cbor::encode_ordered(&Value::Map(entries));
        let protected = verify::ES384_PROTECTED.to_vec();
        let sig: Signature = ch.leaf_key.sign(&verify::sig_structure(&protected, &payload));
        let mut parts = CoseParts { tagged: true, protected, unprotected: vec![], payload, signature: sig.to_bytes().to_vec() };
        if let Some(f) = &self.cose {
            f(&mut parts);
        }
        let mut bytes = testca::cose_bytes(&parts);
        if let Some(f) = &self.bytes {
            f(&mut bytes);
        }
        bytes
    }
}

fn auditor() -> ed25519_dalek::SigningKey {
    testca::ed_key("gate-auditor")
}

fn auditor_pk() -> [u8; 32] {
    auditor().verifying_key().to_bytes()
}

fn body(pcrs: &[(&str, Vec<u8>)]) -> Vec<u8> {
    cbor::encode_canonical(&cbor::map(pcrs.iter().map(|(k, v)| (*k, Value::Bytes(v.clone()))).collect()))
}

fn good_body() -> Vec<u8> {
    body(&[("pcr0", pin(0)), ("pcr1", pin(1)), ("pcr2", pin(2))])
}

fn good_record() -> Vec<u8> {
    testca::sign_envelope(&auditor(), record::GATE_RELEASE_LABEL, &good_body())
}

fn gate_key(doc: &[u8], record: &[u8]) -> Result<[u8; 65], String> {
    verify::gate_key(doc, &NONCE, NOW_MS, record, &auditor_pk()).map(|pk| hpke::serialize_pk(&pk))
}

fn accepted(what: &str, doc: &Doc) {
    assert_eq!(gate_key(&doc.build(), &good_record()), Ok(point()), "{what}");
}

/// The document check `step` rejects the document with `code`, and `gate_key` reports that failure.
fn doc_rejected(what: &str, code: &str, step: &str, doc: &Doc) {
    let bytes = doc.build();
    let d = verify::diagnose_document(&bytes, &Anchor::test_only(ROOT));
    let f = d.result.err().unwrap_or_else(|| panic!("{what}: the document checks passed"));
    assert_eq!((f.code, f.step), (code, step), "{what}: {}", f.detail);
    assert_eq!(gate_key(&bytes, &good_record()), Err(f.detail), "{what}");
}

/// The document passes B1-B10 and C1-C5 at its own timestamp, and `gate_key` rejects it with `error`.
fn gate_rejected(what: &str, error: &str, doc: &Doc) {
    let bytes = doc.build();
    let d = verify::diagnose_document(&bytes, &Anchor::test_only(ROOT));
    if let Err(f) = &d.result {
        panic!("{what}: {} at {}: {}", f.code, f.step, f.detail);
    }
    assert_eq!(gate_key(&bytes, &good_record()), Err(error.to_string()), "{what}");
}

fn record_rejected(what: &str, error: &str, record: &[u8]) {
    assert_eq!(gate_key(&Doc::default().build(), record), Err(error.to_string()), "{what}");
}

#[test]
fn test_root_is_the_committed_one() {
    assert_eq!(testca::root_der(), ROOT);
    assert_eq!(verify::hex(&verify::sha256(ROOT)), "4fb0c3804814b065267c886d9775440f1cbed8961eda0dc010f2be2bc8e0be37");
}

#[test]
fn accepts_a_well_formed_document_and_record() {
    accepted("the well-formed document", &Doc::default());
    accepted("COSE_Sign1 without tag 18", &Doc { cose: Some(Box::new(|p| p.tagged = false)), ..Doc::default() });
    accepted("PCR8 absent", &Doc { pcrs: Some(Box::new(|p| p.retain(|(i, _)| *i != 8))), ..Doc::default() });
    accepted(
        "PCR0-31 present",
        &Doc {
            pcrs: Some(Box::new(|p| {
                for i in 0..32 {
                    if !p.iter().any(|(k, _)| *k == i) {
                        p.push((i, vec![0; 48]));
                    }
                }
                p.sort();
            })),
            ..Doc::default()
        },
    );
    accepted("user_data empty", &Doc { payload: Some(Box::new(|e| set(e, "user_data", Value::Bytes(vec![])))), ..Doc::default() });
    accepted("timestamp 4 minutes old", &Doc { timestamp_offset_ms: -240_000, ..Doc::default() });
    accepted("timestamp 50 seconds ahead", &Doc { timestamp_offset_ms: 50_000, ..Doc::default() });
}

#[test]
fn rejects_a_bad_record() {
    let bad_signature = "invalid gate release record signature";
    let other = testca::ed_key("another-auditor");
    record_rejected("signed by another key", bad_signature, &testca::sign_envelope(&other, record::GATE_RELEASE_LABEL, &good_body()));
    record_rejected("signed under another label", bad_signature, &testca::sign_envelope(&auditor(), b"zdr-poc/v2/audit-statement", &good_body()));
    record_rejected("label without the NUL byte", bad_signature, &testca::sign_envelope(&auditor(), b"zdr-gate/v1 release", &good_body()));
    // Canonical order puts "key" and "sig" before "body", so the last byte is the last byte of pcr2.
    let mut flipped = good_record();
    *flipped.last_mut().unwrap() ^= 1;
    record_rejected("one body bit flipped after signing", bad_signature, &flipped);
    // The auditor's key, with a signature made by another key.
    let sig = {
        use ed25519_dalek::Signer as _;
        let mut msg = record::GATE_RELEASE_LABEL.to_vec();
        msg.extend_from_slice(&good_body());
        other.sign(&msg).to_bytes()
    };
    record_rejected("signature by another key under the auditor's key", bad_signature, &record::envelope_bytes(&auditor_pk(), &sig, &good_body()));
    // A weak (small-order) key with the all-zero signature, given as the auditor key.
    let weak = [0u8; 32];
    let rec = record::envelope_bytes(&weak, &[0; 64], &good_body());
    assert_eq!(verify::gate_key(&Doc::default().build(), &NONCE, NOW_MS, &rec, &weak).err().as_deref(), Some(bad_signature), "weak key");

    let sign = |body: &[u8]| testca::sign_envelope(&auditor(), record::GATE_RELEASE_LABEL, body);
    let env = |entries: Vec<(&str, Value)>| cbor::encode_canonical(&cbor::map(entries));
    let parts = record::parse_envelope(&good_record()).unwrap();
    let (k, s, b) = (Value::Bytes(parts.key.to_vec()), Value::Bytes(parts.sig.to_vec()), Value::Bytes(parts.body.clone()));
    for (what, rec) in [
        ("envelope keys not in canonical order", cbor::encode_ordered(&cbor::map(vec![("body", b.clone()), ("key", k.clone()), ("sig", s.clone())]))),
        ("envelope with an extra key", env(vec![("key", k.clone()), ("sig", s.clone()), ("body", b.clone()), ("note", Value::Null)])),
        ("envelope without sig", env(vec![("key", k.clone()), ("body", b.clone())])),
        ("envelope with a 63-byte sig", env(vec![("key", k.clone()), ("sig", Value::Bytes(vec![0; 63])), ("body", b.clone())])),
        ("envelope with trailing bytes", [good_record(), vec![0]].concat()),
        ("empty record", vec![]),
        ("body with an extra key", sign(&body(&[("pcr0", pin(0)), ("pcr1", pin(1)), ("pcr2", pin(2)), ("pcr8", vec![0; 48])]))),
        ("body without pcr1", sign(&body(&[("pcr0", pin(0)), ("pcr2", pin(2))]))),
        ("body keys not in canonical order", sign(&cbor::encode_ordered(&cbor::map(vec![("pcr2", Value::Bytes(pin(2))), ("pcr1", Value::Bytes(pin(1))), ("pcr0", Value::Bytes(pin(0)))])))),
        ("body that is not a map", sign(&cbor::encode_canonical(&Value::Bytes(pin(0))))),
        ("32-byte pcr0", sign(&body(&[("pcr0", vec![0x11; 32]), ("pcr1", pin(1)), ("pcr2", pin(2))]))),
        ("pcr2 as text", sign(&cbor::encode_canonical(&cbor::map(vec![("pcr0", Value::Bytes(pin(0))), ("pcr1", Value::Bytes(pin(1))), ("pcr2", cbor::text("33"))])))),
    ] {
        assert!(gate_key(&Doc::default().build(), &rec).is_err(), "{what}");
    }

    record_rejected(
        "record for another image",
        "gate DOC pcr1 differs from release or is zero",
        &sign(&body(&[("pcr0", pin(0)), ("pcr1", vec![0x77; 48]), ("pcr2", pin(2))])),
    );
    // A debug-mode enclave reports zero PCRs. A record that pins zeros must not make it pass.
    let zero = sign(&body(&[("pcr0", vec![0; 48]), ("pcr1", vec![0; 48]), ("pcr2", vec![0; 48])]));
    let debug = Doc { pcrs: Some(Box::new(|p| p.iter_mut().for_each(|(_, v)| *v = vec![0; 48]))), ..Doc::default() };
    assert_eq!(gate_key(&debug.build(), &zero), Err("gate DOC pcr0 differs from release or is zero".to_string()));
}

#[test]
fn rejects_what_gate_key_checks_itself() {
    let unexpected = "gate DOC has unexpected nonce, user data or timestamp";
    gate_rejected("another nonce", unexpected, &Doc { payload: Some(Box::new(|e| set(e, "nonce", Value::Bytes(vec![0x5b; 32])))), ..Doc::default() });
    gate_rejected("null nonce", unexpected, &Doc { payload: Some(Box::new(|e| set(e, "nonce", Value::Null))), ..Doc::default() });
    gate_rejected("31-byte nonce", unexpected, &Doc { payload: Some(Box::new(|e| set(e, "nonce", Value::Bytes(vec![0x5a; 31])))), ..Doc::default() });
    gate_rejected("user data present", unexpected, &Doc { payload: Some(Box::new(|e| set(e, "user_data", Value::Bytes(vec![1])))), ..Doc::default() });
    gate_rejected("timestamp 6 minutes old", unexpected, &Doc { timestamp_offset_ms: -360_000, ..Doc::default() });
    gate_rejected("timestamp 2 minutes ahead", unexpected, &Doc { timestamp_offset_ms: 120_000, ..Doc::default() });

    let pcr = |i: u64, v: Vec<u8>| -> Hook<'static, Vec<(u64, Vec<u8>)>> { Some(Box::new(move |p| p.iter_mut().find(|(k, _)| *k == i).unwrap().1 = v.clone())) };
    gate_rejected("PCR0 of another image", "gate DOC pcr0 differs from release or is zero", &Doc { pcrs: pcr(0, vec![0x44; 48]), ..Doc::default() });
    gate_rejected("PCR1 of another image", "gate DOC pcr1 differs from release or is zero", &Doc { pcrs: pcr(1, vec![0x44; 48]), ..Doc::default() });
    gate_rejected("PCR2 of another image", "gate DOC pcr2 differs from release or is zero", &Doc { pcrs: pcr(2, vec![0x44; 48]), ..Doc::default() });
    gate_rejected("PCR2 zero (debug mode)", "gate DOC pcr2 differs from release or is zero", &Doc { pcrs: pcr(2, vec![0; 48]), ..Doc::default() });
    gate_rejected("PCR1 absent", "gate DOC pcr1 differs from release or is zero", &Doc { pcrs: Some(Box::new(|p| p.retain(|(i, _)| *i != 1))), ..Doc::default() });
    gate_rejected("PCR8 nonzero (signed EIF)", "gate DOC PCR8 is nonzero", &Doc { pcrs: pcr(8, vec![1; 48]), ..Doc::default() });

    let key = |v: Value| -> Hook<'static, Vec<(Value, Value)>> { Some(Box::new(move |e| set(e, "public_key", v.clone()))) };
    let bad_key = "invalid gate SEC1 public key";
    gate_rejected("null public key", bad_key, &Doc { payload: key(Value::Null), ..Doc::default() });
    gate_rejected("64-byte public key", bad_key, &Doc { payload: key(Value::Bytes(point()[1..].to_vec())), ..Doc::default() });
    gate_rejected("compressed point", bad_key, &Doc { payload: key(Value::Bytes([&[2u8][..], &point()[1..33]].concat())), ..Doc::default() });
    gate_rejected("point off the curve", bad_key, &Doc { payload: key(Value::Bytes([&[4u8][..], &[0x01; 64][..]].concat())), ..Doc::default() });
    let mut spki = unhex("3059301306072a8648ce3d020106082a8648ce3d030107034200");
    spki.extend_from_slice(&point());
    gate_rejected("91-byte SPKI in place of the SEC1 point", bad_key, &Doc { payload: key(Value::Bytes(spki)), ..Doc::default() });

    // A certificate that was valid at the document timestamp and has expired at the verifier's time.
    let lapsed = Doc {
        timestamp_offset_ms: -120_000,
        chain: Some(Box::new(|l, p| {
            if l == 4 {
                p.not_after = NOW_S - 60;
            }
        })),
        ..Doc::default()
    };
    let bytes = lapsed.build();
    assert!(verify::diagnose_document(&bytes, &Anchor::test_only(ROOT)).result.is_ok());
    let e = gate_key(&bytes, &good_record()).unwrap_err();
    assert!(e.contains("not valid at verifier time"), "{e}");

    // README.md section 10: the DOC is at most 12,288 bytes.
    let mut big = Doc::default().build();
    big.resize(12_289, 0);
    assert_eq!(gate_key(&big, &good_record()), Err("oversize DOC".to_string()));
}

fn unhex(s: &str) -> Vec<u8> {
    (0..s.len() / 2).map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap()).collect()
}

#[test]
fn rejects_a_bad_cose_envelope_or_payload() {
    let cose = |f: fn(&mut CoseParts)| Doc { cose: Some(Box::new(f)), ..Doc::default() };
    let payload = |f: fn(&mut Vec<(Value, Value)>)| Doc { payload: Some(Box::new(f)), ..Doc::default() };
    let bytes = |f: fn(&mut Vec<u8>)| Doc { bytes: Some(Box::new(f)), ..Doc::default() };

    doc_rejected(
        "CBOR tag 98 (COSE_Sign) in place of 18",
        "E_COSE",
        "B1",
        &Doc {
            cose: Some(Box::new(|p| p.tagged = false)),
            bytes: Some(Box::new(|b| {
                let inner = cbor::decode(b, cbor::Mode::Strict).unwrap();
                *b = cbor::encode_ordered(&Value::Tag(98, Box::new(inner)));
            })),
            ..Doc::default()
        },
    );
    doc_rejected("trailing byte after the COSE_Sign1", "E_COSE", "B1", &bytes(|b| b.push(0)));
    doc_rejected("an array of five", "E_COSE", "B1", &bytes(|b| {
        let Value::Tag(18, inner) = cbor::decode(b, cbor::Mode::Strict).unwrap() else { unreachable!() };
        let mut a = inner.as_array().unwrap().clone();
        a.push(Value::Null);
        *b = cbor::encode_ordered(&Value::Array(a));
    }));
    doc_rejected("empty document", "E_COSE", "B1", &bytes(|b| b.clear()));
    doc_rejected("unprotected header {4: kid}", "E_COSE_HEADER", "B2", &cose(|p| p.unprotected = vec![(Value::Uint(4), Value::Bytes(b"kid".to_vec()))]));
    doc_rejected("protected header {1: -7} (ES256)", "E_COSE_HEADER", "B2", &cose(|p| p.protected = vec![0xa1, 0x01, 0x26]));
    doc_rejected("64-byte nonzero signature", "E_COSE", "B3", &cose(|p| p.signature.truncate(64)));
    doc_rejected("non-shortest length head in the payload", "E_DOC_CBOR", "B4", &cose(|p| {
        // Re-encode the final "nonce" bstr(32) head 0x58 0x20 as 0x59 0x00 0x20.
        let n = p.payload.len();
        assert_eq!(&p.payload[n - 34..n - 32], &[0x58, 0x20]);
        let tail = p.payload[n - 32..].to_vec();
        p.payload.truncate(n - 34);
        p.payload.extend_from_slice(&[0x59, 0x00, 0x20]);
        p.payload.extend_from_slice(&tail);
    }));
    doc_rejected("payload with nonce twice", "E_DOC_CBOR", "B4", &payload(|e| {
        let n = e.iter().find(|(k, _)| k.as_text() == Some("nonce")).unwrap().clone();
        e.push(n);
    }));
    doc_rejected("a tag inside the payload", "E_DOC_CBOR", "B4", &payload(|e| set(e, "user_data", Value::Tag(24, Box::new(Value::Bytes(vec![]))))));
    doc_rejected("payload with an integer key", "E_DOC_CBOR", "B4", &payload(|e| e.push((Value::Uint(1), Value::Null))));
    doc_rejected("payload that is an array", "E_DOC_CBOR", "B4", &cose(|p| p.payload = cbor::encode_ordered(&Value::Array(vec![]))));
    doc_rejected("NitroTPM document (nitrotpm_pcrs in place of pcrs)", "E_DOC_NITROTPM", "B5", &payload(|e| {
        e.iter_mut().find(|(k, _)| k.as_text() == Some("pcrs")).unwrap().0 = cbor::text("nitrotpm_pcrs");
    }));
    doc_rejected("extra top-level key", "E_DOC_KEYS", "B6", &payload(|e| e.push((cbor::text("extra"), Value::Bytes(vec![1, 2, 3])))));
    doc_rejected("payload without user_data", "E_DOC_KEYS", "B6", &payload(|e| e.retain(|(k, _)| k.as_text() != Some("user_data"))));
    doc_rejected("timestamp as text", "E_DOC_FIELD", "B7", &payload(|e| set(e, "timestamp", cbor::text("now"))));
    doc_rejected("pcrs as an array", "E_DOC_FIELD", "B7", &payload(|e| set(e, "pcrs", Value::Array(vec![]))));
    doc_rejected("a PCR index that is text", "E_DOC_FIELD", "B7", &payload(|e| set(e, "pcrs", Value::Map(vec![(cbor::text("0"), Value::Bytes(vec![0; 48]))]))));
    doc_rejected("empty certificate", "E_DOC_FIELD", "B7", &payload(|e| set(e, "certificate", Value::Bytes(vec![]))));
    doc_rejected("1025-byte certificate", "E_DOC_FIELD", "B7", &payload(|e| set(e, "certificate", Value::Bytes(vec![0x30; 1025]))));
    doc_rejected("empty cabundle", "E_DOC_FIELD", "B7", &payload(|e| set(e, "cabundle", Value::Array(vec![]))));
    doc_rejected("cabundle of nine", "E_DOC_FIELD", "B7", &payload(|e| set(e, "cabundle", Value::Array(vec![Value::Bytes(vec![0x30]); 9]))));
    doc_rejected("1025-byte public key", "E_DOC_FIELD", "B7", &payload(|e| set(e, "public_key", Value::Bytes(vec![4; 1025]))));
    doc_rejected("nonce as text", "E_DOC_FIELD", "B7", &payload(|e| set(e, "nonce", cbor::text("nonce"))));
    doc_rejected("QEMU's default module_id", "E_DOC_MODULE_ID", "B8", &payload(|e| set(e, "module_id", cbor::text("i-234-enc5678"))));
    doc_rejected("an instance id as module_id", "E_DOC_MODULE_ID", "B8", &payload(|e| set(e, "module_id", cbor::text("i-0123456789abcdef0"))));
    doc_rejected("module_id with upper-case hex", "E_DOC_MODULE_ID", "B8", &payload(|e| set(e, "module_id", cbor::text("i-0123456789ABCDEF0-enc0123456789abcdef"))));
    doc_rejected("digest SHA256", "E_DOC_DIGEST", "B9", &payload(|e| set(e, "digest", cbor::text("SHA256"))));
    doc_rejected("32-byte PCR0", "E_DOC_PCR_SET", "B10", &Doc { pcrs: Some(Box::new(|p| p[0].1 = vec![7; 32])), ..Doc::default() });
}

#[test]
fn rejects_a_bad_chain_or_signature() {
    let certs = |f: fn(&mut Vec<Vec<u8>>, &mut Vec<u8>)| Doc { certs: Some(Box::new(f)), ..Doc::default() };
    let chain = |f: fn(usize, &mut CertParams)| Doc { chain: Some(Box::new(f)), ..Doc::default() };
    let cose = |f: fn(&mut CoseParts)| Doc { cose: Some(Box::new(f)), ..Doc::default() };

    doc_rejected("a self-signed root with the test root's subject and another key", "E_CHAIN_ROOT", "C1", &certs(|cab, _| {
        let k = testca::p384_key("rogue-root");
        cab[0] = testca::cert(&testca::default_params(0, NOW_S), &k, testca::ROOT_CN, &k);
    }));
    doc_rejected("cabundle that starts with the regional intermediate", "E_CHAIN_ROOT", "C1", &certs(|cab, _| {
        cab.remove(0);
    }));
    doc_rejected("the AWS root in a test-hooks build", "E_CHAIN_ROOT", "C1", &certs(|cab, _| cab[0] = zdr_client::roots::AWS_ROOT_G1_DER.to_vec()));
    doc_rejected("leaf signed with ecdsa-with-SHA256", "E_CERT_PARSE", "C2", &chain(|l, p| p.sign_with_sha256 = l == 4));
    doc_rejected("leaf with an unknown critical extension", "E_CERT_PARSE", "C2", &chain(|l, p| p.unknown_critical_ext = l == 4));
    doc_rejected("leaf that is not DER", "E_CERT_PARSE", "C2", &certs(|_, leaf| leaf[0] = 0x31));
    doc_rejected("cabundle [root, zonal, regional, instance]", "E_CHAIN", "C3", &certs(|cab, _| cab.swap(1, 2)));
    doc_rejected("cabundle without the zonal intermediate", "E_CHAIN", "C3", &certs(|cab, _| {
        cab.remove(2);
    }));
    doc_rejected("leaf with basicConstraints CA:TRUE", "E_CHAIN", "C3", &chain(|l, p| {
        if l == 4 {
            p.ca = Some(true);
        }
    }));
    doc_rejected("leaf keyUsage keyCertSign only", "E_CHAIN", "C3", &chain(|l, p| {
        if l == 4 {
            p.key_usage = Some(testca::KU_KEY_CERT_SIGN);
        }
    }));
    doc_rejected("leaf without keyUsage", "E_CHAIN", "C3", &chain(|l, p| {
        if l == 4 {
            p.key_usage = None;
        }
    }));
    doc_rejected("zonal intermediate without keyCertSign", "E_CHAIN", "C3", &chain(|l, p| {
        if l == 2 {
            p.key_usage = Some(testca::KU_DIGITAL_SIGNATURE);
        }
    }));
    doc_rejected("zonal intermediate that is not a CA", "E_CHAIN", "C3", &chain(|l, p| {
        if l == 2 {
            p.ca = Some(false);
        }
    }));
    doc_rejected("regional pathLenConstraint 0 above two more CAs", "E_CHAIN", "C3", &chain(|l, p| {
        if l == 1 {
            p.path_len = Some(0);
        }
    }));
    doc_rejected("leaf issued by a key that is not the instance key", "E_CHAIN", "C3", &certs(|_, leaf| {
        let k = testca::p384_key("rogue-instance");
        *leaf = testca::cert(&testca::default_params(4, NOW_S), &testca::level_key(4), testca::CNS[3], &k);
    }));
    doc_rejected("leaf expired an hour before the document", "E_CERT_VALIDITY", "C4", &chain(|l, p| {
        if l == 4 {
            p.not_before = NOW_S - 4 * 3600;
            p.not_after = NOW_S - 3600;
        }
    }));
    doc_rejected("zonal intermediate valid only from an hour after the document", "E_CERT_VALIDITY", "C4", &chain(|l, p| {
        if l == 2 {
            p.not_before = NOW_S + 3600;
        }
    }));
    doc_rejected("one signature bit flipped", "E_SIGNATURE", "C5", &cose(|p| p.signature[10] ^= 1));
    doc_rejected("payload altered after signing", "E_SIGNATURE", "C5", &cose(|p| {
        let n = p.payload.len();
        p.payload[n - 1] ^= 1; // the last nonce byte
    }));
    doc_rejected("signature by another key", "E_SIGNATURE", "C5", &cose(|p| {
        let s: Signature = testca::p384_key("rogue-leaf").sign(&verify::sig_structure(&p.protected, &p.payload));
        p.signature = s.to_bytes().to_vec();
    }));
    // 96 zero bytes as the signature of a document with a real chain. A dev-unsigned build takes a
    // zero signature for QEMU's unsigned document and then requires zero certificates (C0).
    let zero_step = if cfg!(feature = "dev-unsigned") { "C0" } else { "C5" };
    doc_rejected("zero signature with a real chain", "E_SIGNATURE", zero_step, &cose(|p| p.signature = vec![0; 96]));
}

/// QEMU's virtio-nsm document: untagged, protected {1: -1}, a zero signature, a zero certificate
/// and a cabundle of one zero entry. Only a `dev-unsigned` build accepts it.
#[test]
fn qemu_unsigned_document() {
    for sig_len in [64, 96] {
        let doc = Doc {
            certs: Some(Box::new(|cab, leaf| {
                *cab = vec![vec![0; 64]];
                *leaf = vec![0; 64];
            })),
            cose: Some(Box::new(move |p| {
                p.tagged = false;
                p.protected = verify::QEMU_PROTECTED.to_vec();
                p.signature = vec![0; sig_len];
            })),
            ..Doc::default()
        };
        if cfg!(feature = "dev-unsigned") {
            accepted("QEMU's unsigned document in a dev-unsigned build", &doc);
        } else {
            doc_rejected("QEMU's unsigned document", "E_COSE_HEADER", "B2", &doc);
        }
    }
}
