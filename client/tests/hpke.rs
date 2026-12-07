//! RFC 9180 Appendix A.3.1 (test-vectors/hpke/, see the provenance file) and the HPKE use of the
//! gate's LOAD (README.md section 1).

use serde::Deserialize;
use zdr_client::hpke;

#[derive(Deserialize)]
struct Encryption {
    aad: String,
    ct: String,
    nonce: String,
    pt: String,
}

#[derive(Deserialize)]
struct Export {
    exporter_context: String,
    #[serde(rename = "L")]
    l: usize,
    exported_value: String,
}

#[derive(Deserialize)]
struct Vector {
    mode: u8,
    kem_id: u16,
    kdf_id: u16,
    aead_id: u16,
    info: String,
    #[serde(rename = "ikmE")]
    ikm_e: String,
    #[serde(rename = "pkEm")]
    pk_em: String,
    #[serde(rename = "skEm")]
    sk_em: String,
    #[serde(rename = "ikmR")]
    ikm_r: String,
    #[serde(rename = "pkRm")]
    pk_rm: String,
    #[serde(rename = "skRm")]
    sk_rm: String,
    enc: String,
    shared_secret: String,
    key_schedule_context: String,
    secret: String,
    key: String,
    base_nonce: String,
    exporter_secret: String,
    encryptions: Vec<Encryption>,
    exports: Vec<Export>,
}

fn h(s: &str) -> Vec<u8> {
    assert!(s.len().is_multiple_of(2));
    (0..s.len() / 2).map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap()).collect()
}

#[test]
fn rfc9180_a31() {
    let j = std::fs::read(concat!(env!("CARGO_MANIFEST_DIR"), "/test-vectors/hpke/rfc9180-a3-1.json")).unwrap();
    let v: Vector = serde_json::from_slice(&j).unwrap();
    assert_eq!((v.mode, v.kem_id, v.kdf_id, v.aead_id), (0, hpke::KEM_ID, hpke::KDF_ID, hpke::AEAD_ID));
    let sk_e = hpke::derive_key_pair(&h(&v.ikm_e)).unwrap();
    let sk_r = hpke::derive_key_pair(&h(&v.ikm_r)).unwrap();
    assert_eq!(sk_e.to_bytes().to_vec(), h(&v.sk_em), "DeriveKeyPair(ikmE)");
    assert_eq!(sk_r.to_bytes().to_vec(), h(&v.sk_rm), "DeriveKeyPair(ikmR)");
    assert_eq!(hpke::serialize_pk(&sk_e.public_key()).to_vec(), h(&v.pk_em), "pkEm");
    let pk_r = hpke::deserialize_pk(&h(&v.pk_rm)).unwrap();
    assert_eq!(hpke::serialize_pk(&sk_r.public_key()).to_vec(), h(&v.pk_rm), "pkRm");
    let (enc, ctx, trace, shared_secret) = hpke::setup_base_s_with(&sk_e, &pk_r, &h(&v.info));
    assert_eq!(enc.to_vec(), h(&v.enc), "enc");
    assert_eq!(shared_secret, h(&v.shared_secret), "shared_secret");
    assert_eq!(trace.key_schedule_context, h(&v.key_schedule_context), "key_schedule_context");
    assert_eq!(trace.secret, h(&v.secret), "secret");
    assert_eq!(ctx.key(), h(&v.key), "key");
    assert_eq!(ctx.base_nonce(), h(&v.base_nonce), "base_nonce");
    assert_eq!(ctx.exporter_secret(), h(&v.exporter_secret), "exporter_secret");
    let rctx = hpke::setup_base_r(&enc, &sk_r, &h(&v.info)).unwrap();
    // The RFC prints the encryptions with these sequence numbers; each nonce is base_nonce XOR seq.
    let seqs = [0u64, 1, 2, 4, 255, 256];
    assert_eq!(v.encryptions.len(), seqs.len());
    let base = h(&v.base_nonce);
    for (e, seq) in v.encryptions.iter().zip(seqs) {
        let mut nonce = base.clone();
        for (n, s) in nonce[4..].iter_mut().zip(seq.to_be_bytes()) {
            *n ^= s;
        }
        assert_eq!(nonce, h(&e.nonce), "nonce of seq {seq}");
        assert_eq!(ctx.seal_seq(seq, &h(&e.aad), &h(&e.pt)).unwrap(), h(&e.ct), "seal seq {seq}");
        assert_eq!(rctx.open_seq(seq, &h(&e.aad), &h(&e.ct)).unwrap().to_vec(), h(&e.pt), "open seq {seq}");
    }
    assert_eq!(v.exports.len(), 3);
    for e in &v.exports {
        let want = h(&e.exported_value);
        assert_eq!(ctx.export(&h(&e.exporter_context), e.l).to_vec(), want, "sender export {}", e.exporter_context);
        assert_eq!(rctx.export(&h(&e.exporter_context), e.l).to_vec(), want, "recipient export {}", e.exporter_context);
    }
}

/// LOAD as `zdr-client session` builds it: enc, then K_w sealed with empty AAD at sequence 0; the
/// REQ and REP keys are 16-byte exports. A recipient with the private key recovers all three.
#[test]
fn gate_load_round_trip() {
    const INFO: &[u8] = b"zdr-gate/v1";
    let sk = hpke::derive_key_pair(b"test ikm for the gate round trip").unwrap();
    let pk = hpke::deserialize_pk(&hpke::serialize_pk(&sk.public_key())).unwrap();
    let k_w = [0x77u8; 16];
    let (enc, mut ctx) = hpke::setup_base_s(&pk, INFO).unwrap();
    let mut load = enc.to_vec();
    load.extend(ctx.seal(&[], &k_w).unwrap());
    assert_eq!(load.len(), 65 + 16 + 16);
    let mut gate = hpke::setup_base_r(&load[..65], &sk, INFO).unwrap();
    assert_eq!(gate.open(&[], &load[65..]).unwrap().to_vec(), k_w);
    for label in [&b"zdr-gate/v1 req"[..], b"zdr-gate/v1 rep"] {
        assert_eq!(ctx.export(label, 16), gate.export(label, 16));
    }
    assert_ne!(ctx.export(b"zdr-gate/v1 req", 16), ctx.export(b"zdr-gate/v1 rep", 16));
    // Another info string, another key or a changed ciphertext does not open.
    assert!(hpke::setup_base_r(&load[..65], &sk, b"zdr-gate/v2").unwrap().open(&[], &load[65..]).is_err());
    let other = hpke::derive_key_pair(b"another recipient").unwrap();
    assert!(hpke::setup_base_r(&load[..65], &other, INFO).unwrap().open(&[], &load[65..]).is_err());
    let mut bad = load.clone();
    *bad.last_mut().unwrap() ^= 1;
    assert!(hpke::setup_base_r(&bad[..65], &sk, INFO).unwrap().open(&[], &bad[65..]).is_err());
    assert!(hpke::deserialize_pk(&[4u8; 65]).is_err());
}
