//! Test-only signer for the native gate's NSM socket.
use p384::ecdsa::{signature::Signer, Signature};
use std::{
    fs,
    io::{Read, Write},
    path::Path,
    time::{SystemTime, UNIX_EPOCH},
};
use zdr_client::{
    cbor::{self, Value},
    record, testca, verify,
};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let args: Vec<_> = std::env::args().skip(1).collect();
    let pins = [0x11u8, 0x22, 0x33].map(|v| Value::Bytes(vec![v; 48]));
    if args.len() == 2 && args[0] == "record" {
        let path = &args[1];
        let key = testca::ed_key("gate-auditor");
        let body = cbor::encode_canonical(&cbor::map(
            ["pcr0", "pcr1", "pcr2"].into_iter().zip(pins).collect(),
        ));
        let dir = Path::new(path);
        fs::write(dir.join("auditor"), key.verifying_key().to_bytes())?;
        fs::write(
            dir.join("record"),
            testca::sign_envelope(&key, record::GATE_RELEASE_LABEL, &body),
        )?;
        return Ok(());
    }
    let [variant] = args.as_slice() else {
        return Err("expected document variant or record DIR".into());
    };
    let mut challenge = [0; 32];
    let mut point = [0; 65];
    std::io::stdin().read_exact(&mut challenge)?;
    std::io::stdin().read_exact(&mut point)?;
    let now = SystemTime::now().duration_since(UNIX_EPOCH)?;
    let chain = testca::chain(now.as_secs() as i64, &|_, _| {});
    let mut pcrs: Vec<_> = pins
        .into_iter()
        .enumerate()
        .map(|(i, v)| (Value::Uint(i as u64), v))
        .collect();
    match variant.as_str() {
        "nonce" => challenge[0] ^= 1,
        "point" => point[0] = 0,
        "pcr2" => pcrs[2].1 = Value::Bytes(vec![0x44; 48]),
        "pcr8" => pcrs.push((Value::Uint(8), Value::Bytes(vec![1; 48]))),
        "zero8" => pcrs.push((Value::Uint(8), Value::Bytes(vec![0; 48]))),
        "ok" => (),
        _ => return Err("unknown variant".into()),
    }
    let payload = cbor::encode_ordered(&cbor::map(vec![
        (
            "module_id",
            cbor::text("i-0123456789abcdef0-enc0123456789abcdef"),
        ),
        ("digest", cbor::text("SHA384")),
        ("timestamp", Value::Uint(now.as_millis() as u64)),
        ("pcrs", Value::Map(pcrs)),
        ("certificate", Value::Bytes(chain.leaf)),
        (
            "cabundle",
            Value::Array(chain.cabundle.into_iter().map(Value::Bytes).collect()),
        ),
        ("nonce", Value::Bytes(challenge.to_vec())),
        ("public_key", Value::Bytes(point.to_vec())),
        ("user_data", Value::Null),
    ]));
    let protected = verify::ES384_PROTECTED.to_vec();
    let sig: Signature = chain
        .leaf_key
        .sign(&verify::sig_structure(&protected, &payload));
    let doc = testca::cose_bytes(&testca::CoseParts {
        tagged: true,
        protected,
        unprotected: vec![],
        payload,
        signature: sig.to_bytes().to_vec(),
    });
    let response = cbor::map(vec![(
        "Attestation",
        cbor::map(vec![("document", Value::Bytes(doc))]),
    )]);
    std::io::stdout().write_all(&cbor::encode_ordered(&response))?;
    Ok(())
}
