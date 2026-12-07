//! Genuine AWS Nitro documents (test-vectors/real-aws/, see provenance.json; three published by
//! evervault, one from our first AWS run, whose payload map has an indefinite length): stages B and C
//! of the verifier (COSE, schema, chain to the pinned AWS Root-G1, ES384 signature) at each
//! document's own timestamp. The first test is diagnostic only. Runs in every build (no test root
//! involved). Writes build/client/real-aws-docs.json.
//!
//! The second test runs the gate's acceptance path, `verify::gate_key`, on the same documents. The
//! evervault documents are not session documents of the gate, and it never accepts them. Our own is
//! an archived session document of the gate on AWS, whose certificates have expired: `gate_key`
//! accepts it only at its own timestamp, with a record of its PCR0–2.

use std::path::Path;
use zdr_client::cbor::{self, Mode, TextMap, Value};
use zdr_client::roots::Anchor;
use zdr_client::verify::{self, hex, Status};
use zdr_client::{hpke, record, x509};

const DIR: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/test-vectors/real-aws");

#[test]
fn real_aws_documents_pass_cose_schema_chain_signature() {
    let anchor = Anchor::aws_root_g1().unwrap();
    let mut out = Vec::new();
    for name in ["evervault-beta-valid.cose", "evervault-beta-debug-mode.cose", "evervault-ga-valid.cose", "zdr-gate-m7a-2026-12-01.cose"] {
        let doc = std::fs::read(Path::new(DIR).join(name)).unwrap();
        let d = verify::diagnose_document(&doc, &anchor);
        for c in &d.checks {
            println!("{name}: [{:?}] {} {} {}", c.status, c.id, c.name, c.detail);
        }
        let ok = d.result.as_ref().unwrap_or_else(|f| panic!("{name}: {} at {}: {}", f.code, f.step, f.detail));
        assert!(d.checks.iter().all(|c| c.status != Status::FAIL));
        // Raw observations of the encoding, for the evidence file.
        let v = cbor::decode(&doc, Mode::Strict).unwrap();
        let tagged = matches!(v, cbor::Value::Tag(18, _));
        let arr = match &v {
            cbor::Value::Tag(_, i) => i.as_array().unwrap().clone(),
            x => x.as_array().unwrap().clone(),
        };
        let payload = arr[2].as_bytes().unwrap();
        let pv = cbor::decode_nsm_payload(payload).unwrap();
        let indefinite = payload.first() == Some(&0xbf);
        let canonical = cbor::decode(payload, Mode::Canonical).is_ok();
        let pm = TextMap::new(&pv).unwrap();
        let keys: Vec<&str> = pm.keys();
        let null_fields: Vec<&str> = ["public_key", "user_data", "nonce"].into_iter().filter(|k| matches!(pm.get(k), Some(cbor::Value::Null))).collect();
        let mut certs = vec![pm.bytes("certificate").unwrap().to_vec()];
        for c in pm.array("cabundle").unwrap().iter().rev() {
            certs.push(c.as_bytes().unwrap().to_vec());
        }
        let certs_j: Vec<serde_json::Value> = certs
            .iter()
            .map(|c| {
                let p = x509::parse(c).unwrap();
                serde_json::json!({
                    "subject": p.subject_cn, "der_len": c.len(),
                    "not_before_ms": p.not_before_ms, "not_after_ms": p.not_after_ms,
                    "lifetime_hours": (p.not_after_ms - p.not_before_ms) as f64 / 3.6e6,
                    "basic_constraints_ca": p.ca, "path_len": p.path_len,
                    "ku_digital_signature": p.ku_digital_signature, "ku_key_cert_sign": p.ku_key_cert_sign,
                })
            })
            .collect();
        let checks: Vec<serde_json::Value> =
            d.checks.iter().map(|c| serde_json::json!({"id": c.id, "name": c.name, "status": format!("{:?}", c.status), "detail": c.detail})).collect();
        let zero_pcrs: Vec<u64> = ok.pcrs.iter().filter(|(_, v)| v.iter().all(|b| *b == 0)).map(|(i, _)| *i).collect();
        println!("{name}: all-zero PCRs {zero_pcrs:?}");
        out.push(serde_json::json!({
            "file": name,
            "sha256": hex(&verify::sha256(&doc)),
            "checks": checks,
            "observed": {
                "cose_tag_18": tagged,
                "protected_header_hex": hex(arr[0].as_bytes().unwrap()),
                "payload_len": payload.len(),
                "payload_key_order": keys,
                "payload_canonical_cbor": canonical,
                "payload_map_indefinite_length": indefinite,
                "null_optional_fields": null_fields,
                "module_id": ok.module_id,
                "module_id_matches_classic_format": verify::module_id_ok(&ok.module_id),
                "timestamp_ms": ok.timestamp_ms,
                "pcr_indices": ok.pcrs.iter().map(|(i, _)| *i).collect::<Vec<_>>(),
                "all_zero_pcrs": zero_pcrs,
                "pcr0": hex(&ok.pcrs.iter().find(|(i, _)| *i == 0).unwrap().1),
                "cabundle_len": ok.cabundle_len,
                "public_key_len": ok.public_key_len, "user_data_len": ok.user_data_len, "nonce_len": ok.nonce_len,
                "chain_leaf_to_root": certs_j,
            }
        }));
    }
    let ev = std::env::var_os("ZDR_EVIDENCE_DIR").map(std::path::PathBuf::from)
        .unwrap_or_else(|| Path::new(env!("CARGO_MANIFEST_DIR")).join("../build/client"));
    std::fs::create_dir_all(&ev).unwrap();
    std::fs::write(ev.join("real-aws-docs.json"), serde_json::to_string_pretty(&serde_json::json!({
        "test": "client/tests/real_aws.rs",
        "anchor": "AWS Nitro Enclaves Root-G1 (pinned, client/roots)",
        "mode": "verify::diagnose_document: stages B1-B10 and C1-C5 at each document's own timestamp; B7 without this protocol's public_key/user_data/nonce requirements; B10 informational",
        "documents": out,
    })).unwrap() + "\n").unwrap();
}

/// What a real document carries, read without the verifier.
struct Fields {
    timestamp_ms: u64,
    nonce: Option<Vec<u8>>,
    public_key: Option<Vec<u8>>,
    pcrs: [Vec<u8>; 3],
}

fn fields(doc: &[u8]) -> Fields {
    let v = cbor::decode(doc, Mode::Strict).unwrap();
    let arr = match &v {
        Value::Tag(_, i) => i.as_array().unwrap().clone(),
        x => x.as_array().unwrap().clone(),
    };
    let pv = cbor::decode_nsm_payload(arr[2].as_bytes().unwrap()).unwrap();
    let pm = TextMap::new(&pv).unwrap();
    let pcrs = pm.get("pcrs").unwrap().as_map().unwrap();
    let pcr = |i: u64| pcrs.iter().find(|(k, _)| k.as_uint() == Some(i)).unwrap().1.as_bytes().unwrap().to_vec();
    let opt = |k: &str| pm.get(k).unwrap().as_bytes().map(|b| b.to_vec());
    Fields { timestamp_ms: pm.uint("timestamp").unwrap(), nonce: opt("nonce"), public_key: opt("public_key"), pcrs: [pcr(0), pcr(1), pcr(2)] }
}

/// `gate_key` (README.md section 10) on the real documents, at each document's own time, with a
/// record of its PCR0-2 signed by an auditor key made here.
///
/// zdr-gate-m7a-2026-12-01.cose is a gate DOC from AWS: a 32-byte nonce, a 65-byte SEC1 key, no
/// user data, PCR0-2 nonzero and PCR8 zero. A default build pins AWS Nitro Root-G1 and accepts it,
/// and rejects it once the nonce, the time, the record or one signature byte is wrong. The three
/// evervault documents are not gate DOCs: they pass the document checks and fail on the nonce.
/// A `test-hooks` build pins the test CA's root, so every real document fails at C1 there.
#[test]
fn gate_key_on_real_documents() {
    use ed25519_dalek::{Signer, SigningKey};
    let auditor = SigningKey::from_bytes(&[0x42; 32]);
    let auditor_pk = auditor.verifying_key().to_bytes();
    let record = |pcrs: &[Vec<u8>; 3]| {
        let entries = ["pcr0", "pcr1", "pcr2"].into_iter().zip(pcrs).map(|(k, v)| (k, Value::Bytes(v.clone()))).collect();
        let body = cbor::encode_canonical(&cbor::map(entries));
        let sig = auditor.sign(&[record::GATE_RELEASE_LABEL, &body[..]].concat()).to_bytes();
        record::envelope_bytes(&auditor_pk, &sig, &body)
    };
    let gate_key = |doc: &[u8], nonce: &[u8; 32], now_ms: u64, rec: &[u8]| verify::gate_key(doc, nonce, now_ms, rec, &auditor_pk).map(|k| hpke::serialize_pk(&k).to_vec());
    let err = |e: &str| Err(e.to_string());
    let other_root = "cabundle[0] is not byte-identical to the pinned root";
    let unexpected = "gate DOC has unexpected nonce, user data or timestamp";

    for name in ["evervault-beta-valid.cose", "evervault-beta-debug-mode.cose", "evervault-ga-valid.cose"] {
        let doc = std::fs::read(Path::new(DIR).join(name)).unwrap();
        let f = fields(&doc);
        assert_ne!(f.nonce.as_ref().map(|n| n.len()), Some(32), "{name}");
        let want = if cfg!(feature = "test-hooks") { other_root } else { unexpected };
        assert_eq!(gate_key(&doc, &[0; 32], f.timestamp_ms, &record(&f.pcrs)), err(want), "{name}");
    }

    let doc = std::fs::read(Path::new(DIR).join("zdr-gate-m7a-2026-12-01.cose")).unwrap();
    let f = fields(&doc);
    let (now, key) = (f.timestamp_ms, f.public_key.clone().unwrap());
    let nonce: [u8; 32] = f.nonce.clone().unwrap().try_into().unwrap();
    let good = record(&f.pcrs);
    assert_eq!(key.len(), 65);
    if cfg!(feature = "test-hooks") {
        assert_eq!(gate_key(&doc, &nonce, now, &good), err(other_root));
        return;
    }
    assert_eq!(gate_key(&doc, &nonce, now, &good), Ok(key.clone()));
    // The DOC may be up to 5 minutes old.
    assert_eq!(gate_key(&doc, &nonce, now + 299_000, &good), Ok(key));
    assert_eq!(gate_key(&doc, &nonce, now + 301_000, &good), err(unexpected));
    // The leaf certificate lasts 3 hours and starts 3.5 s before the document.
    for at in [now + 4 * 3_600_000, now - 60_000] {
        let e = gate_key(&doc, &nonce, at, &good).unwrap_err();
        assert!(e.contains("not valid at verifier time"), "{e}");
    }
    let mut other_nonce = nonce;
    other_nonce[31] ^= 1;
    assert_eq!(gate_key(&doc, &other_nonce, now, &good), err(unexpected));
    for i in 0..3 {
        let mut pcrs = f.pcrs.clone();
        pcrs[i][47] ^= 1;
        assert_eq!(gate_key(&doc, &nonce, now, &record(&pcrs)), err(&format!("gate DOC pcr{i} differs from release or is zero")));
    }
    assert_eq!(verify::gate_key(&doc, &nonce, now, &good, &[9; 32]).err(), Some("invalid gate release record signature".to_string()));
    // The last byte of the document is the last byte of the ES384 signature.
    let mut forged = doc.clone();
    *forged.last_mut().unwrap() ^= 1;
    assert_eq!(gate_key(&forged, &nonce, now, &good), err("signature over Sig_structure does not verify with the leaf key"));
}
