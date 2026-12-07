//! The signed envelope of the gate release record (README.md section 10).
//!
//! The record is one canonical CBOR map `{"key": bstr32, "sig": bstr64, "body": bstr}`. `key` is
//! the auditor's raw Ed25519 public key, and `sig` is its signature over a label followed by
//! `body`. `verify::gate_key` checks the record against the auditor key the user gave and reads
//! PCR0–2 from `body`.

use crate::cbor::{self, Mode, TextMap, Value};
use ed25519_dalek::{Signature, VerifyingKey};

/// What the auditor signs: these bytes, then `body`.
pub const GATE_RELEASE_LABEL: &[u8] = b"zdr-gate/v1 release\0";

#[derive(Clone, Debug)]
pub struct Envelope {
    pub key: [u8; 32],
    pub sig: [u8; 64],
    pub body: Vec<u8>,
}

pub fn parse_envelope(bytes: &[u8]) -> Result<Envelope, String> {
    let v = cbor::decode(bytes, Mode::Canonical).map_err(|e| format!("not canonical CBOR: {e}"))?;
    let m = TextMap::new(&v)?;
    m.require_keys(&["key", "sig", "body"])?;
    Ok(Envelope { key: m.bytes_n("key")?, sig: m.bytes_n("sig")?, body: m.bytes("body")?.to_vec() })
}

/// True if `sig` is `key`'s strict Ed25519 signature over `label || body`. A weak key is rejected.
pub fn verify_envelope(env: &Envelope, label: &[u8]) -> bool {
    let Ok(vk) = VerifyingKey::from_bytes(&env.key) else { return false };
    if vk.is_weak() {
        return false;
    }
    let mut msg = label.to_vec();
    msg.extend_from_slice(&env.body);
    vk.verify_strict(&msg, &Signature::from_bytes(&env.sig)).is_ok()
}

/// The envelope's encoding (used by the test CA and by auditors' tooling).
pub fn envelope_bytes(key: &[u8; 32], sig: &[u8; 64], body: &[u8]) -> Vec<u8> {
    cbor::encode_canonical(&cbor::map(vec![
        ("key", Value::Bytes(key.to_vec())),
        ("sig", Value::Bytes(sig.to_vec())),
        ("body", Value::Bytes(body.to_vec())),
    ]))
}

#[cfg(test)]
mod tests {
    use super::*;
    use ed25519_dalek::{Signer, SigningKey};

    fn signed(key: &SigningKey, label: &[u8], body: &[u8]) -> Vec<u8> {
        let sig = key.sign(&[label, body].concat()).to_bytes();
        envelope_bytes(&key.verifying_key().to_bytes(), &sig, body)
    }

    #[test]
    fn envelope_signature() {
        let key = SigningKey::from_bytes(&[7; 32]);
        let rec = signed(&key, GATE_RELEASE_LABEL, b"body");
        let env = parse_envelope(&rec).unwrap();
        assert_eq!((env.key, env.body.as_slice()), (key.verifying_key().to_bytes(), &b"body"[..]));
        assert!(verify_envelope(&env, GATE_RELEASE_LABEL));
        // The label is part of the signed bytes, with its NUL.
        assert!(!verify_envelope(&env, b"zdr-gate/v1 release"));
        assert!(!verify_envelope(&env, b"zdr-poc/v2/audit-statement"));
        let mut other = env.clone();
        other.body = b"bodz".to_vec();
        assert!(!verify_envelope(&other, GATE_RELEASE_LABEL));
        let mut other = env.clone();
        other.sig[0] ^= 1;
        assert!(!verify_envelope(&other, GATE_RELEASE_LABEL));
        let mut other = env.clone();
        other.key = SigningKey::from_bytes(&[8; 32]).verifying_key().to_bytes();
        assert!(!verify_envelope(&other, GATE_RELEASE_LABEL));
    }

    #[test]
    fn weak_key_rejected() {
        // The identity point (y = 1) has order 1: the all-zero R with S = 0 satisfies the
        // unchecked equation for every message.
        let mut key = [0u8; 32];
        key[0] = 1;
        let vk = VerifyingKey::from_bytes(&key).unwrap();
        assert!(vk.is_weak());
        let mut sig = [0u8; 64];
        sig[0] = 1;
        let env = Envelope { key, sig, body: b"body".to_vec() };
        assert!(!verify_envelope(&env, GATE_RELEASE_LABEL));
    }

    #[test]
    fn envelope_schema() {
        let (k, s, b) = (Value::Bytes(vec![1; 32]), Value::Bytes(vec![2; 64]), Value::Bytes(vec![3]));
        let enc = |e: Vec<(&str, Value)>| cbor::encode_canonical(&cbor::map(e));
        assert!(parse_envelope(&enc(vec![("key", k.clone()), ("sig", s.clone()), ("body", b.clone())])).is_ok());
        // Canonical order is "key", "sig", "body". Any other order is rejected.
        assert!(parse_envelope(&cbor::encode_ordered(&cbor::map(vec![("body", b.clone()), ("key", k.clone()), ("sig", s.clone())]))).is_err());
        assert!(parse_envelope(&enc(vec![("key", k.clone()), ("sig", s.clone())])).is_err());
        assert!(parse_envelope(&enc(vec![("key", k.clone()), ("sig", s.clone()), ("body", b.clone()), ("extra", b.clone())])).is_err());
        assert!(parse_envelope(&enc(vec![("key", Value::Bytes(vec![1; 31])), ("sig", s.clone()), ("body", b.clone())])).is_err());
        assert!(parse_envelope(&enc(vec![("key", k.clone()), ("sig", Value::Bytes(vec![2; 65])), ("body", b.clone())])).is_err());
        assert!(parse_envelope(&enc(vec![("key", k.clone()), ("sig", s.clone()), ("body", cbor::text("x"))])).is_err());
        let mut trailing = enc(vec![("key", k), ("sig", s), ("body", b)]);
        trailing.push(0);
        assert!(parse_envelope(&trailing).is_err());
        assert!(parse_envelope(&[]).is_err());
    }
}
