use super::*;

#[allow(dead_code)]
mod vectors {
    include!("../tests/fixtures/rfc9180_a3.rs");

    // Decode into caller stack storage to keep every image argument below 4 GiB.
    fn decode(text: &str, out: &mut [u8]) -> usize {
        assert!(text.len().is_multiple_of(2));
        for (i, pair) in text.as_bytes().chunks_exact(2).enumerate() {
            out[i] = u8::from_str_radix(core::str::from_utf8(pair).unwrap(), 16).unwrap();
        }
        text.len() / 2
    }
    pub(super) fn bytes<const N: usize>(text: &str) -> [u8; N] {
        let mut out = [0; N];
        assert_eq!(decode(text, &mut out), N);
        out
    }

    pub(super) fn run() {
        use super::*;
        assert!(keypair(&[0; 32]).is_none());
        assert!(keypair(&[255; 32]).is_none());
        let (mut sk, pk) = keypair(&bytes(SK_RM)).unwrap();
        assert_eq!(pk, bytes(PK_RM));
        let enc = bytes(ENC);
        let shared = decap(&sk, &enc).unwrap();
        assert_eq!(shared.0, bytes(SHARED));
        let context = schedule(&shared.0, &bytes::<20>(INFO)).unwrap();
        assert_eq!(context.key.0, bytes(KEY));
        assert_eq!(context.nonce.0, bytes(BASE_NONCE));
        assert_eq!(context.exporter.0, bytes(EXPORTER_SECRET));
        for (seq, aad, n, ct) in ENCRYPTIONS {
            let mut nonce = context.nonce.0;
            for (b, s) in nonce[4..].iter_mut().zip(seq.to_be_bytes()) {
                *b ^= s;
            }
            assert_eq!(nonce, bytes(n));
            let mut buf = bytes::<45>(ct);
            let mut a = [0; 16];
            let size = decode(aad, &mut a);
            assert!(gcm_open(&context.key.0, &nonce, &a[..size], &mut buf));
            assert_eq!(buf[..29], bytes::<29>(PT));
            gcm_seal(&context.key.0, &nonce, &a[..size], &mut buf, 29);
            assert_eq!(buf, bytes(ct));
        }
        for (ctx, expected) in EXPORTS {
            let mut b = [0; 16];
            let size = decode(ctx, &mut b);
            assert_eq!(context.export::<32>(&b[..size]).unwrap().0, bytes(expected));
        }
        // Same RFC KEM keys, gate-specific info/AAD/export labels. Expected
        // values computed independently with Python hmac and cryptography AESGCM.
        let mut load = bytes("41a89a9b6db1831a23ce4b7fc41fd9480f24f677e7bc7985525d600ded8e560a");
        let (kw, mut keys) = open_load(&sk, &enc, &load).unwrap();
        assert_eq!(kw, core::array::from_fn(|i| i as u8));
        assert_eq!(keys.k_req, bytes("38dc7996dd3ed6f8489e533594ee5490"));
        assert_eq!(keys.k_rep, bytes("1480071104b164d5e92c58a41357f5bd"));
        load[31] ^= 1;
        assert!(open_load(&sk, &enc, &load).is_none());
        let mut bad = enc;
        bad[64] ^= 1;
        assert!(decap(&sk, &bad).is_err());
        bad[0] = 2;
        assert!(decap(&sk, &bad).is_err());
        zeroize_keys(&mut keys);
        zeroize_secret(&mut sk);
        assert_eq!((keys.k_req, keys.k_rep, sk.0), ([0; 16], [0; 16], [0; 32]));
    }
}

extern "C" fn run_vectors() {
    vectors::run();
    // NIST GCM examples, zero key/IV with empty and one-block plaintexts.
    for (len, expected) in [
        (0, "58e2fccefa7e3061367f1d57a4e7455a"),
        (
            16,
            "0388dace60b6a392f328c2b971b2fe78ab6e47d42cec13bdf53a67b21257bddf",
        ),
    ] {
        let mut buf = [0; 33];
        buf[len + 16] = 0xa5;
        gcm_seal(&[0; 16], &[0; 12], &[], &mut buf, len);
        assert_eq!(buf[len + 16], 0xa5);
        let ct = &mut buf[..len + 16];
        if len == 0 {
            assert_eq!(ct, vectors::bytes::<16>(expected));
        } else {
            assert_eq!(ct, vectors::bytes::<32>(expected));
        }
        assert!(gcm_open(&[0; 16], &[0; 12], &[], ct));
        assert!(ct[..len].iter().all(|&v| v == 0));
        ct[len] ^= 1;
        assert!(!gcm_open(&[0; 16], &[0; 12], &[], ct));
    }
    assert!(!gcm_open(&[0; 16], &[0; 12], &[], &mut [0; 15]));
}

// Use the same low static stack layout as the gate's per-record entry. There
// is a single test, so only one caller can occupy this stack.
core::arch::global_asm!(
    r#"
    .pushsection .bss
    .balign 16
    .skip 262144
.Ltest_stack_top:
    .popsection
    .text
    .global gate_test_on_low_stack
gate_test_on_low_stack:
    push r12
    mov r12, rsp
    lea rsp, [rip + .Ltest_stack_top]
    call rdi
    mov rsp, r12
    pop r12
    ret
"#
);
unsafe extern "C" {
    fn gate_test_on_low_stack(test: extern "C" fn());
}

#[test]
fn image_vectors() {
    unsafe {
        gate_test_on_low_stack(run_vectors);
    }
}
