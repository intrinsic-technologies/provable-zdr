//! Trust anchors.
//!
//! A release build has exactly one anchor: the AWS Nitro Enclaves Root-G1 certificate in
//! client/roots/, checked against its pinned SHA-256 fingerprint every time it is loaded.
//! A test anchor can be constructed only when the crate is built with the `test-ca` feature.

use sha2::{Digest, Sha256};

pub const AWS_ROOT_G1_DER: &[u8] = include_bytes!("../roots/aws-nitro-enclaves-root-g1.der");
/// 64:1A:03:21:A3:E2:44:EF:E4:56:46:31:95:D6:06:31:7E:D7:CD:CC:3C:17:56:E0:98:93:F3:C6:8F:79:BB:5B
pub const AWS_ROOT_G1_SHA256: [u8; 32] = [
    0x64, 0x1a, 0x03, 0x21, 0xa3, 0xe2, 0x44, 0xef, 0xe4, 0x56, 0x46, 0x31, 0x95, 0xd6, 0x06, 0x31, 0x7e, 0xd7, 0xcd, 0xcc, 0x3c, 0x17,
    0x56, 0xe0, 0x98, 0x93, 0xf3, 0xc6, 0x8f, 0x79, 0xbb, 0x5b,
];

#[derive(Clone, Debug)]
pub struct Anchor {
    der: Vec<u8>,
    pub label: &'static str,
}

impl Anchor {
    /// The pinned AWS root. Fails (E_ROOT_PIN) if the embedded bytes do not match the pin.
    pub fn aws_root_g1() -> Result<Anchor, String> {
        let fp: [u8; 32] = Sha256::digest(AWS_ROOT_G1_DER).into();
        if fp != AWS_ROOT_G1_SHA256 {
            return Err("embedded AWS Nitro Enclaves Root-G1 does not match its pinned SHA-256 fingerprint".into());
        }
        Ok(Anchor { der: AWS_ROOT_G1_DER.to_vec(), label: "AWS Nitro Enclaves Root-G1 (pinned)" })
    }

    /// A test-only anchor. Exists only in builds with the `test-ca` feature.
    #[cfg(feature = "test-ca")]
    pub fn test_only(der: &[u8]) -> Anchor {
        Anchor { der: der.to_vec(), label: "TEST-ONLY root (test-ca build)" }
    }

    pub fn der(&self) -> &[u8] {
        &self.der
    }
}
