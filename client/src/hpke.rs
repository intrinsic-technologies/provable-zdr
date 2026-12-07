//! RFC 9180 HPKE, base mode only, for one suite: KEM 0x0010 DHKEM(P-256, HKDF-SHA256),
//! KDF 0x0001 HKDF-SHA256, AEAD 0x0001 AES-128-GCM (README.md section 1).
//!
//! Composed from RustCrypto primitives (p256 ECDH, hkdf, aes-gcm). Checked against RFC 9180
//! Appendix A.3.1 (tests/hpke.rs).

use aes_gcm::aead::{Aead, KeyInit, Payload};
use aes_gcm::{Aes128Gcm, Nonce};
use hkdf::Hkdf;
use p256::elliptic_curve::sec1::ToEncodedPoint;
use p256::{PublicKey, SecretKey};
use sha2::Sha256;
use zeroize::{Zeroize, Zeroizing};

pub const KEM_ID: u16 = 0x0010;
pub const KDF_ID: u16 = 0x0001;
pub const AEAD_ID: u16 = 0x0001;
pub const N_SECRET: usize = 32;
pub const N_K: usize = 16;
pub const N_N: usize = 12;
pub const N_H: usize = 32;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum HpkeError {
    BadPublicKey,
    DeriveKeyPair,
    Open,
    Seal,
}

fn kem_suite_id() -> Vec<u8> {
    let mut s = b"KEM".to_vec();
    s.extend_from_slice(&KEM_ID.to_be_bytes());
    s
}

fn hpke_suite_id() -> Vec<u8> {
    let mut s = b"HPKE".to_vec();
    s.extend_from_slice(&KEM_ID.to_be_bytes());
    s.extend_from_slice(&KDF_ID.to_be_bytes());
    s.extend_from_slice(&AEAD_ID.to_be_bytes());
    s
}

fn labeled_extract(suite: &[u8], salt: &[u8], label: &[u8], ikm: &[u8]) -> Zeroizing<[u8; 32]> {
    let mut labeled = Zeroizing::new(Vec::with_capacity(7 + suite.len() + label.len() + ikm.len()));
    labeled.extend_from_slice(b"HPKE-v1");
    labeled.extend_from_slice(suite);
    labeled.extend_from_slice(label);
    labeled.extend_from_slice(ikm);
    let (prk, _) = Hkdf::<Sha256>::extract(Some(salt), &labeled);
    let mut out = Zeroizing::new([0u8; 32]);
    out.copy_from_slice(&prk);
    out
}

fn labeled_expand(suite: &[u8], prk: &[u8], label: &[u8], info: &[u8], len: usize) -> Zeroizing<Vec<u8>> {
    let mut labeled = Vec::with_capacity(2 + 7 + suite.len() + label.len() + info.len());
    labeled.extend_from_slice(&(len as u16).to_be_bytes());
    labeled.extend_from_slice(b"HPKE-v1");
    labeled.extend_from_slice(suite);
    labeled.extend_from_slice(label);
    labeled.extend_from_slice(info);
    let hk = Hkdf::<Sha256>::from_prk(prk).expect("PRK length");
    let mut out = Zeroizing::new(vec![0u8; len]);
    hk.expand(&labeled, &mut out).expect("expand length");
    out
}

/// RFC 9180 section 7.1.3 DeriveKeyPair for P-256 (bitmask 0xff).
pub fn derive_key_pair(ikm: &[u8]) -> Result<SecretKey, HpkeError> {
    let suite = kem_suite_id();
    let dkp_prk = labeled_extract(&suite, b"", b"dkp_prk", ikm);
    for counter in 0u8..=255 {
        let bytes = labeled_expand(&suite, &dkp_prk[..], b"candidate", &[counter], 32);
        if let Ok(sk) = SecretKey::from_slice(&bytes) {
            return Ok(sk);
        }
    }
    Err(HpkeError::DeriveKeyPair)
}

pub fn serialize_pk(pk: &PublicKey) -> [u8; 65] {
    let ep = pk.to_encoded_point(false);
    let mut out = [0u8; 65];
    out.copy_from_slice(ep.as_bytes());
    out
}

pub fn deserialize_pk(b: &[u8]) -> Result<PublicKey, HpkeError> {
    if b.len() != 65 || b[0] != 0x04 {
        return Err(HpkeError::BadPublicKey);
    }
    PublicKey::from_sec1_bytes(b).map_err(|_| HpkeError::BadPublicKey)
}

fn dh(sk: &SecretKey, pk: &PublicKey) -> Zeroizing<[u8; 32]> {
    let ss = p256::ecdh::diffie_hellman(sk.to_nonzero_scalar(), pk.as_affine());
    let mut out = Zeroizing::new([0u8; 32]);
    out.copy_from_slice(ss.raw_secret_bytes());
    out
}

fn extract_and_expand(dh: &[u8], kem_context: &[u8]) -> Zeroizing<Vec<u8>> {
    let suite = kem_suite_id();
    let eae_prk = labeled_extract(&suite, b"", b"eae_prk", dh);
    labeled_expand(&suite, &eae_prk[..], b"shared_secret", kem_context, N_SECRET)
}

/// Encap with a caller-supplied ephemeral key (deterministic; used by Encap and the vectors).
pub fn encap_with(sk_e: &SecretKey, pk_r: &PublicKey) -> (Zeroizing<Vec<u8>>, [u8; 65]) {
    let enc = serialize_pk(&sk_e.public_key());
    let d = dh(sk_e, pk_r);
    let mut kem_context = enc.to_vec();
    kem_context.extend_from_slice(&serialize_pk(pk_r));
    (extract_and_expand(&d[..], &kem_context), enc)
}

pub fn decap(enc: &[u8], sk_r: &SecretKey) -> Result<Zeroizing<Vec<u8>>, HpkeError> {
    let pk_e = deserialize_pk(enc)?;
    let d = dh(sk_r, &pk_e);
    let mut kem_context = enc.to_vec();
    kem_context.extend_from_slice(&serialize_pk(&sk_r.public_key()));
    Ok(extract_and_expand(&d[..], &kem_context))
}

/// Base-mode encryption context (RFC 9180 section 5.1, mode_base = 0).
pub struct Context {
    key: Zeroizing<[u8; N_K]>,
    base_nonce: [u8; N_N],
    exporter_secret: Zeroizing<[u8; N_H]>,
    seq: u64,
}

impl Drop for Context {
    fn drop(&mut self) {
        self.base_nonce.zeroize();
    }
}

pub struct ScheduleTrace {
    pub key_schedule_context: Vec<u8>,
    pub secret: Vec<u8>,
}

fn key_schedule(shared_secret: &[u8], info: &[u8]) -> (Context, ScheduleTrace) {
    let suite = hpke_suite_id();
    let psk_id_hash = labeled_extract(&suite, b"", b"psk_id_hash", b"");
    let info_hash = labeled_extract(&suite, b"", b"info_hash", info);
    let mut ctx = vec![0u8]; // mode_base
    ctx.extend_from_slice(&psk_id_hash[..]);
    ctx.extend_from_slice(&info_hash[..]);
    let secret = labeled_extract(&suite, shared_secret, b"secret", b"");
    let key = labeled_expand(&suite, &secret[..], b"key", &ctx, N_K);
    let base_nonce = labeled_expand(&suite, &secret[..], b"base_nonce", &ctx, N_N);
    let exp = labeled_expand(&suite, &secret[..], b"exp", &ctx, N_H);
    let mut c = Context {
        key: Zeroizing::new([0u8; N_K]),
        base_nonce: [0u8; N_N],
        exporter_secret: Zeroizing::new([0u8; N_H]),
        seq: 0,
    };
    c.key.copy_from_slice(&key);
    c.base_nonce.copy_from_slice(&base_nonce);
    c.exporter_secret.copy_from_slice(&exp);
    (c, ScheduleTrace { key_schedule_context: ctx, secret: secret.to_vec() })
}

impl Context {
    pub fn key(&self) -> &[u8] {
        &self.key[..]
    }
    pub fn base_nonce(&self) -> &[u8] {
        &self.base_nonce
    }
    pub fn exporter_secret(&self) -> &[u8] {
        &self.exporter_secret[..]
    }
    fn nonce(&self, seq: u64) -> [u8; N_N] {
        let mut n = self.base_nonce;
        let s = seq.to_be_bytes();
        for i in 0..8 {
            n[N_N - 8 + i] ^= s[i];
        }
        n
    }
    pub fn seal_seq(&self, seq: u64, aad: &[u8], pt: &[u8]) -> Result<Vec<u8>, HpkeError> {
        let cipher = Aes128Gcm::new_from_slice(&self.key[..]).map_err(|_| HpkeError::Seal)?;
        let n = self.nonce(seq);
        cipher.encrypt(&Nonce::from(n), Payload { msg: pt, aad }).map_err(|_| HpkeError::Seal)
    }
    pub fn open_seq(&self, seq: u64, aad: &[u8], ct: &[u8]) -> Result<Zeroizing<Vec<u8>>, HpkeError> {
        let cipher = Aes128Gcm::new_from_slice(&self.key[..]).map_err(|_| HpkeError::Open)?;
        let n = self.nonce(seq);
        cipher
            .decrypt(&Nonce::from(n), Payload { msg: ct, aad })
            .map(Zeroizing::new)
            .map_err(|_| HpkeError::Open)
    }
    pub fn seal(&mut self, aad: &[u8], pt: &[u8]) -> Result<Vec<u8>, HpkeError> {
        let ct = self.seal_seq(self.seq, aad, pt)?;
        self.seq += 1;
        Ok(ct)
    }
    pub fn open(&mut self, aad: &[u8], ct: &[u8]) -> Result<Zeroizing<Vec<u8>>, HpkeError> {
        let pt = self.open_seq(self.seq, aad, ct)?;
        self.seq += 1;
        Ok(pt)
    }
    /// RFC 9180 section 5.3 Export.
    pub fn export(&self, exporter_context: &[u8], len: usize) -> Zeroizing<Vec<u8>> {
        labeled_expand(&hpke_suite_id(), &self.exporter_secret[..], b"sec", exporter_context, len)
    }
}

/// SetupBaseS with a caller-supplied ephemeral key.
pub fn setup_base_s_with(sk_e: &SecretKey, pk_r: &PublicKey, info: &[u8]) -> ([u8; 65], Context, ScheduleTrace, Vec<u8>) {
    let (ss, enc) = encap_with(sk_e, pk_r);
    let (ctx, tr) = key_schedule(&ss, info);
    (enc, ctx, tr, ss.to_vec())
}

/// SetupBaseS with a fresh ephemeral key: ikm from getrandom, then DeriveKeyPair.
pub fn setup_base_s(pk_r: &PublicKey, info: &[u8]) -> Result<([u8; 65], Context), HpkeError> {
    let mut ikm = Zeroizing::new([0u8; 32]);
    getrandom::getrandom(&mut ikm[..]).map_err(|_| HpkeError::Seal)?;
    let sk_e = derive_key_pair(&ikm[..])?;
    let (enc, ctx, _, _) = setup_base_s_with(&sk_e, pk_r, info);
    Ok((enc, ctx))
}

pub fn setup_base_r(enc: &[u8], sk_r: &SecretKey, info: &[u8]) -> Result<Context, HpkeError> {
    let ss = decap(enc, sk_r)?;
    Ok(key_schedule(&ss, info).0)
}
