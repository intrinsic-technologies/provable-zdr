//! X.509 path rules for the Nitro attestation PKI (steps C2-C4).
//!
//! Only what the Nitro PKI uses is accepted: v3 certificates, ecdsa-with-SHA384 signatures,
//! P-384 subject keys. Parsing is strict DER (the `der` crate); the to-be-signed bytes are
//! taken verbatim from the input.

use der::asn1::ObjectIdentifier;
use der::{Decode, Encode};
use p384::ecdsa::signature::Verifier;
use p384::ecdsa::{DerSignature, VerifyingKey};
use x509_cert::ext::pkix::{BasicConstraints, KeyUsage};
use x509_cert::Certificate;

pub const OID_ECDSA_SHA384: ObjectIdentifier = ObjectIdentifier::new_unwrap("1.2.840.10045.4.3.3");
pub const OID_EC_PUBLIC_KEY: ObjectIdentifier = ObjectIdentifier::new_unwrap("1.2.840.10045.2.1");
pub const OID_SECP384R1: ObjectIdentifier = ObjectIdentifier::new_unwrap("1.3.132.0.34");
pub const OID_BASIC_CONSTRAINTS: ObjectIdentifier = ObjectIdentifier::new_unwrap("2.5.29.19");
pub const OID_KEY_USAGE: ObjectIdentifier = ObjectIdentifier::new_unwrap("2.5.29.15");
pub const OID_SKI: ObjectIdentifier = ObjectIdentifier::new_unwrap("2.5.29.14");
pub const OID_AKI: ObjectIdentifier = ObjectIdentifier::new_unwrap("2.5.29.35");

pub const MAX_CABUNDLE: usize = 8;

#[derive(Debug)]
pub struct ParsedCert {
    pub tbs: Vec<u8>,
    pub subject: Vec<u8>,
    pub issuer: Vec<u8>,
    pub subject_cn: String,
    pub not_before_ms: u64,
    pub not_after_ms: u64,
    pub key: VerifyingKey,
    pub sig_der: Vec<u8>,
    pub ca: Option<bool>,
    pub path_len: Option<u8>,
    pub ku_digital_signature: Option<bool>,
    pub ku_key_cert_sign: Option<bool>,
}

/// Read one DER TLV header at `buf[pos..]`; returns (tag, header_len, content_len).
fn tlv(buf: &[u8], pos: usize) -> Option<(u8, usize, usize)> {
    let tag = *buf.get(pos)?;
    let l0 = *buf.get(pos + 1)?;
    if l0 < 0x80 {
        return Some((tag, 2, l0 as usize));
    }
    let n = (l0 & 0x7f) as usize;
    if n == 0 || n > 3 {
        return None;
    }
    let mut len = 0usize;
    for i in 0..n {
        len = (len << 8) | *buf.get(pos + 2 + i)? as usize;
    }
    Some((tag, 2 + n, len))
}

/// The raw TBSCertificate bytes: first element of the outer SEQUENCE.
fn raw_tbs(der: &[u8]) -> Option<Vec<u8>> {
    let (t, h, l) = tlv(der, 0)?;
    if t != 0x30 || h + l != der.len() {
        return None;
    }
    let (t2, h2, l2) = tlv(der, h)?;
    if t2 != 0x30 {
        return None;
    }
    der.get(h..h + h2 + l2).map(|s| s.to_vec())
}

fn cn_of(name: &x509_cert::name::Name) -> String {
    name.to_string()
}

pub fn parse(der: &[u8]) -> Result<ParsedCert, String> {
    let cert = Certificate::from_der(der).map_err(|e| format!("DER: {e}"))?;
    let reenc = cert.to_der().map_err(|e| format!("re-encode: {e}"))?;
    if reenc != der {
        return Err("not distinguished (re-encoding differs)".into());
    }
    let tbs = &cert.tbs_certificate;
    if tbs.version != x509_cert::Version::V3 {
        return Err("not a v3 certificate".into());
    }
    if cert.signature_algorithm.oid != OID_ECDSA_SHA384 || cert.signature_algorithm.parameters.is_some() {
        return Err("signatureAlgorithm is not ecdsa-with-SHA384 (no parameters)".into());
    }
    if tbs.signature != cert.signature_algorithm {
        return Err("tbs.signature differs from signatureAlgorithm".into());
    }
    if tbs.issuer_unique_id.is_some() || tbs.subject_unique_id.is_some() {
        return Err("unique identifiers present".into());
    }
    let spki = &tbs.subject_public_key_info;
    if spki.algorithm.oid != OID_EC_PUBLIC_KEY {
        return Err("subject key is not id-ecPublicKey".into());
    }
    let curve = spki
        .algorithm
        .parameters
        .as_ref()
        .and_then(|p| p.decode_as::<ObjectIdentifier>().ok())
        .ok_or("EC parameters missing or not a named curve")?;
    if curve != OID_SECP384R1 {
        return Err("subject key curve is not secp384r1".into());
    }
    let pk_bytes = spki.subject_public_key.as_bytes().ok_or("public key bit string has unused bits")?;
    if pk_bytes.len() != 97 || pk_bytes[0] != 0x04 {
        return Err("subject key is not an uncompressed P-384 point".into());
    }
    let key = VerifyingKey::from_sec1_bytes(pk_bytes).map_err(|_| "subject key not on P-384")?;
    let nb = tbs.validity.not_before.to_unix_duration().as_millis() as u64;
    let na = tbs.validity.not_after.to_unix_duration().as_millis() as u64;
    let sig_der = cert.signature.as_bytes().ok_or("signature bit string has unused bits")?.to_vec();

    let mut ca = None;
    let mut path_len = None;
    let mut ku_ds = None;
    let mut ku_kcs = None;
    let mut seen: Vec<ObjectIdentifier> = Vec::new();
    for ext in tbs.extensions.iter().flatten() {
        if seen.contains(&ext.extn_id) {
            return Err(format!("duplicate extension {}", ext.extn_id));
        }
        seen.push(ext.extn_id);
        if ext.extn_id == OID_BASIC_CONSTRAINTS {
            let bc = BasicConstraints::from_der(ext.extn_value.as_bytes()).map_err(|e| format!("basicConstraints: {e}"))?;
            if bc.ca && !ext.critical {
                return Err("basicConstraints CA:TRUE not marked critical".into());
            }
            ca = Some(bc.ca);
            path_len = bc.path_len_constraint;
        } else if ext.extn_id == OID_KEY_USAGE {
            let ku = KeyUsage::from_der(ext.extn_value.as_bytes()).map_err(|e| format!("keyUsage: {e}"))?;
            ku_ds = Some(ku.digital_signature());
            ku_kcs = Some(ku.key_cert_sign());
        } else if ext.extn_id == OID_SKI || ext.extn_id == OID_AKI {
            // informational
        } else if ext.critical {
            return Err(format!("unknown critical extension {}", ext.extn_id));
        }
    }
    let raw = raw_tbs(der).ok_or("cannot locate TBSCertificate")?;
    Ok(ParsedCert {
        tbs: raw,
        subject: tbs.subject.to_der().map_err(|e| e.to_string())?,
        issuer: tbs.issuer.to_der().map_err(|e| e.to_string())?,
        subject_cn: cn_of(&tbs.subject),
        not_before_ms: nb,
        not_after_ms: na,
        key,
        sig_der,
        ca,
        path_len,
        ku_digital_signature: ku_ds,
        ku_key_cert_sign: ku_kcs,
    })
}

/// C3: chain structure. `chain[0]` is the leaf, `chain[last]` the root.
pub fn check_chain(chain: &[ParsedCert]) -> Result<(), String> {
    let n = chain.len();
    if n < 2 {
        return Err("chain shorter than leaf + root".into());
    }
    for (i, c) in chain.iter().enumerate() {
        let issuer = if i + 1 < n { &chain[i + 1] } else { c };
        if c.issuer != issuer.subject {
            return Err(format!("certificate {i} ({}) issuer does not equal the next certificate's subject", c.subject_cn));
        }
        let sig = DerSignature::from_bytes(&c.sig_der).map_err(|_| format!("certificate {i}: malformed ECDSA signature"))?;
        let sig = p384::ecdsa::Signature::try_from(sig).map_err(|_| format!("certificate {i}: malformed ECDSA signature"))?;
        issuer
            .key
            .verify(&c.tbs, &sig)
            .map_err(|_| format!("certificate {i} ({}): signature does not verify under its issuer", c.subject_cn))?;
        if i == 0 {
            if c.ca == Some(true) {
                return Err("leaf certificate is a CA".into());
            }
            if c.ku_digital_signature != Some(true) {
                return Err("leaf keyUsage lacks digitalSignature (or keyUsage absent)".into());
            }
        } else {
            if c.ca != Some(true) {
                return Err(format!("certificate {i} ({}) is not a CA (basicConstraints)", c.subject_cn));
            }
            if c.ku_key_cert_sign != Some(true) {
                return Err(format!("certificate {i} ({}) keyUsage lacks keyCertSign", c.subject_cn));
            }
            // Number of non-self-issued intermediate CAs below this one (the leaf excluded).
            let below = i - 1;
            if let Some(pl) = c.path_len {
                if below > pl as usize {
                    return Err(format!("certificate {i} ({}) pathLenConstraint {pl} exceeded ({below} CAs below)", c.subject_cn));
                }
            }
        }
    }
    Ok(())
}

/// C4: every certificate valid at each of `times_ms`.
pub fn check_validity(chain: &[ParsedCert], times_ms: &[(&str, u64)]) -> Result<(), String> {
    for (i, c) in chain.iter().enumerate() {
        for (what, t) in times_ms {
            if *t < c.not_before_ms || *t > c.not_after_ms {
                return Err(format!(
                    "certificate {i} ({}) not valid at {what} {} ms (validity {}..{} ms)",
                    c.subject_cn, t, c.not_before_ms, c.not_after_ms
                ));
            }
        }
    }
    Ok(())
}
