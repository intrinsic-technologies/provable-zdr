//! zdr-client: the client of the provable-zdr gate (README.md section 10).
//!
//! Before a session the client verifies the enclave's AWS Nitro attestation document and an
//! auditor-signed record of PCR0-2 (`verify`, `record`). It then seals the weights key to the
//! attested HPKE key and exchanges fixed-size requests and replies with the gate through the relay
//! (`gate`, `hpke`, `http`). `gate` also holds `seal-weights` and `replay`.
//!
//! Module graph: `gate` uses `verify`, `hpke` and `http`; `verify` uses `record`, `cbor`, `x509`,
//! `roots` and `hpke`; `record` uses `cbor`. `testca` is test-only.

pub mod cbor;
pub mod gate;
pub mod hpke;
pub mod http;
pub mod record;
pub mod roots;
pub mod verify;
pub mod x509;

#[cfg(feature = "test-ca")]
pub mod testca;
