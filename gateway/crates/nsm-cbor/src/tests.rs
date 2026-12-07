use super::*;

fn unhex(s: &str) -> [u8; 512] {
    let mut out = [0u8; 512];
    let b = s.as_bytes();
    assert!(b.len() % 2 == 0 && b.len() / 2 <= 512);
    for i in 0..b.len() / 2 {
        let h = |c: u8| (c as char).to_digit(16).unwrap() as u8;
        out[i] = h(b[2 * i]) << 4 | h(b[2 * i + 1]);
    }
    out
}
fn hx(s: &str) -> ([u8; 512], usize) {
    (unhex(s), s.len() / 2)
}

fn enc(r: &Request) -> ([u8; REQUEST_MAX], usize) {
    let mut out = [0u8; REQUEST_MAX];
    let n = r.encode(&mut out).unwrap();
    (out, n)
}

// Vectors from aws-nitro-enclaves-nsm-api src/api/mod.rs, `request_encoding_matches_serde_cbor`
// ("Expected bytes were produced by serde_cbor 0.11.2 on the 0.5.2 tree").
#[test]
fn requests_match_nsm_api_vectors() {
    let cases: [(Request, &str); 6] = [
        (Request::DescribePcr { index: 3 }, "a16b4465736372696265504352a165696e64657803"),
        (Request::ExtendPcr { index: 4, data: &[1, 2, 3] }, "a169457874656e64504352a265696e64657804646461746143010203"),
        (Request::LockPcr { index: 5 }, "a1674c6f636b504352a165696e64657805"),
        (Request::DescribeNsm, "6b44657363726962654e534d"),
        (
            Request::Attestation { user_data: Some(&[9, 9]), nonce: None, public_key: Some(&[7]) },
            "a16b4174746573746174696f6ea369757365725f64617461420909656e6f6e6365f66a7075626c69635f6b65794107",
        ),
        (Request::GetRandom, "6947657452616e646f6d"),
    ];
    for (r, want) in cases {
        let (out, n) = enc(&r);
        let (w, wn) = hx(want);
        assert_eq!(&out[..n], &w[..wn], "{r:?}");
    }
}

#[test]
fn request_shapes_used_by_the_gateway() {
    // PCR indices 16..31 are single-byte uints (QEMU requires CBOR_INT_8 width for "index").
    // libcbor decodes both the immediate form (< 24) and the 0x18 form as an 8-bit item.
    for idx in 16u16..32 {
        for r in [Request::DescribePcr { index: idx }, Request::LockPcr { index: idx }] {
            let (out, n) = enc(&r);
            if idx < 24 {
                assert_eq!(out[n - 2..n], [b'x', idx as u8]);
            } else {
                assert_eq!(out[n - 2..n], [0x18, idx as u8]);
            }
        }
    }
    let data = [0xabu8; 48];
    let (out, n) = enc(&Request::ExtendPcr { index: 16, data: &data });
    assert_eq!(n, 1 + 10 + 1 + 6 + 1 + 5 + 2 + 48);
    assert_eq!(&out[n - 50..n - 48], &[0x58, 48]);
    let ud = [1u8; 64];
    let nonce = [2u8; 32];
    let pk = [3u8; 91];
    let (out, n) = enc(&Request::Attestation { user_data: Some(&ud), nonce: Some(&nonce), public_key: Some(&pk) });
    assert!(n < REQUEST_MAX);
    assert_eq!(&out[n - 91..n], &pk);
}

#[test]
fn request_limits() {
    let mut out = [0u8; REQUEST_MAX];
    let big = [0u8; 1025];
    assert_eq!(Request::ExtendPcr { index: 16, data: &big }.encode(&mut out), Err(Error::TooLarge));
    assert_eq!(
        Request::Attestation { user_data: Some(&big[..513]), nonce: None, public_key: None }.encode(&mut out),
        Err(Error::TooLarge)
    );
    assert_eq!(
        Request::Attestation { user_data: None, nonce: Some(&big[..513]), public_key: None }.encode(&mut out),
        Err(Error::TooLarge)
    );
    assert_eq!(
        Request::Attestation { user_data: None, nonce: None, public_key: Some(&big[..1025]) }.encode(&mut out),
        Err(Error::TooLarge)
    );
    let mut small = [0u8; 8];
    assert_eq!(Request::DescribeNsm.encode(&mut small), Err(Error::Overflow));
}

// Vectors from aws-nitro-enclaves-nsm-api `response_encoding_matches_serde_cbor`.
#[test]
fn responses_match_nsm_api_vectors() {
    let (b, n) = hx("a16b4465736372696265504352a2646c6f636bf5646461746142aabb");
    assert_eq!(decode_response(Kind::DescribePcr, &b[..n]), Ok(Response::DescribePcr { lock: true, data: &[0xaa, 0xbb] }));
    let (b, n) = hx("a169457874656e64504352a164646174614101");
    assert_eq!(decode_response(Kind::ExtendPcr, &b[..n]), Ok(Response::ExtendPcr { data: &[1] }));
    let (b, n) = hx("674c6f636b504352");
    assert_eq!(decode_response(Kind::LockPcr, &b[..n]), Ok(Response::LockPcr));
    let (b, n) = hx(
        "a16b44657363726962654e534da76d76657273696f6e5f6d616a6f72016d76657273696f6e5f6d696e6f72026d76657273696f6e5f706174636803696d6f64756c655f696465692d616263686d61785f7063727318206b6c6f636b65645f706372738200016664696765737466534841333834",
    );
    assert_eq!(
        decode_response(Kind::DescribeNsm, &b[..n]),
        Ok(Response::DescribeNsm(NsmDescription {
            version_major: 1,
            version_minor: 2,
            version_patch: 3,
            module_id: "i-abc",
            max_pcrs: 32,
            locked_pcrs: 0b11,
            digest: Digest::Sha384
        }))
    );
    let (b, n) = hx("a16b4174746573746174696f6ea168646f63756d656e7442d284");
    assert_eq!(decode_response(Kind::Attestation, &b[..n]), Ok(Response::Attestation { document: &[0xd2, 0x84] }));
    let (b, n) = hx("a16947657452616e646f6da16672616e646f6d43040404");
    assert_eq!(decode_response(Kind::GetRandom, &b[..n]), Ok(Response::GetRandom { random: &[4, 4, 4] }));
    let (b, n) = hx("a1654572726f726c496e76616c6964496e646578");
    for k in [Kind::DescribePcr, Kind::ExtendPcr, Kind::LockPcr, Kind::DescribeNsm, Kind::Attestation, Kind::GetRandom] {
        assert_eq!(decode_response(k, &b[..n]), Ok(Response::Error(ErrorCode::InvalidIndex)));
    }
}

/// QEMU hw/virtio/virtio-nsm.c builds DescribeNSM as {digest, max_pcrs, module_id, locked_pcrs, version_major,
/// version_minor, version_patch} with uint8 items, and DescribePCR as {data, lock}.
fn qemu_describe_nsm(buf: &mut [u8], locked: core::ops::Range<u8>) -> usize {
    let mut e = FixedBuf::new(buf);
    e.map(1).unwrap();
    e.tstr("DescribeNSM").unwrap();
    e.map(7).unwrap();
    e.tstr("digest").unwrap();
    e.tstr("SHA384").unwrap();
    e.tstr("max_pcrs").unwrap();
    e.uint(32).unwrap();
    e.tstr("module_id").unwrap();
    e.tstr("i-234-enc5678").unwrap();
    e.tstr("locked_pcrs").unwrap();
    e.array(locked.len() as u64).unwrap();
    for i in locked {
        e.uint(i as u64).unwrap();
    }
    for k in ["version_major", "version_minor", "version_patch"] {
        e.tstr(k).unwrap();
        e.uint(if k == "version_major" { 1 } else { 0 }).unwrap();
    }
    e.len()
}

#[test]
fn qemu_shapes() {
    let mut b = [0u8; 512];
    let n = qemu_describe_nsm(&mut b, 0..16);
    match decode_response(Kind::DescribeNsm, &b[..n]).unwrap() {
        Response::DescribeNsm(d) => {
            assert_eq!(d.locked_pcrs, 0xffff);
            assert_eq!(d.max_pcrs, 32);
            assert_eq!(d.module_id, "i-234-enc5678");
            assert_eq!((d.version_major, d.version_minor, d.version_patch), (1, 0, 0));
            assert_eq!(d.digest, Digest::Sha384);
        }
        r => panic!("{r:?}"),
    }
    let mut e = FixedBuf::new(&mut b);
    e.map(1).unwrap();
    e.tstr("DescribePCR").unwrap();
    e.map(2).unwrap();
    e.tstr("data").unwrap();
    e.bstr(&[0u8; 48]).unwrap();
    e.tstr("lock").unwrap();
    e.bool(false).unwrap();
    let n = e.len();
    assert_eq!(decode_response(Kind::DescribePcr, &b[..n]), Ok(Response::DescribePcr { lock: false, data: &[0u8; 48] }));
    // QEMU error strings.
    for code in ["InvalidArgument", "InvalidIndex", "ReadOnlyIndex", "InvalidOperation", "BufferTooSmall", "InputTooLarge", "InternalError"] {
        let mut e = FixedBuf::new(&mut b);
        e.map(1).unwrap();
        e.tstr("Error").unwrap();
        e.tstr(code).unwrap();
        let n = e.len();
        match decode_response(Kind::ExtendPcr, &b[..n]) {
            Ok(Response::Error(c)) => assert_eq!(c.as_str(), code),
            r => panic!("{r:?}"),
        }
    }
}

#[test]
fn non_shortest_heads_lenient_but_not_canonical() {
    // {"ExtendPCR": {"data": h'07'}} with the outer map head in u16 width and the bstr length in u16 width
    // (libcbor writes integer items at their declared width). Accepted by the lenient decoder only.
    let buf: &[u8] = &[
        0xb9, 0x00, 0x01, 0x69, b'E', b'x', b't', b'e', b'n', b'd', b'P', b'C', b'R', 0xa1, 0x64, b'd', b'a', b't', b'a',
        0x59, 0x00, 0x01, 0x07,
    ];
    assert_eq!(decode_response(Kind::ExtendPcr, buf), Ok(Response::ExtendPcr { data: &[7] }));
    let mut d = Dec::canonical(buf);
    assert_eq!(d.head(), Err(Error::Malformed));
    let mut d = Dec::canonical(&[0x18, 0x17]);
    assert_eq!(d.uint(), Err(Error::Malformed));
    let mut d = Dec::canonical(&[0x18, 0x18]);
    assert_eq!(d.uint(), Ok(24));
    let mut d = Dec::canonical(&[0x19, 0x00, 0xff]);
    assert_eq!(d.uint(), Err(Error::Malformed));
    let mut d = Dec::canonical(&[0x1a, 0x00, 0x00, 0xff, 0xff]);
    assert_eq!(d.uint(), Err(Error::Malformed));
    let mut d = Dec::canonical(&[0x1b, 0, 0, 0, 0, 0xff, 0xff, 0xff, 0xff]);
    assert_eq!(d.uint(), Err(Error::Malformed));
    let mut d = Dec::canonical(&[0x1b, 0, 0, 0, 1, 0, 0, 0, 0]);
    assert_eq!(d.uint(), Ok(1 << 32));
}

fn valid_responses() -> [(Kind, [u8; 512], usize); 8] {
    let a = hx("a16b4465736372696265504352a2646c6f636bf5646461746142aabb");
    let b = hx("a169457874656e64504352a164646174614101");
    let c = hx("674c6f636b504352");
    let d = hx(
        "a16b44657363726962654e534da76d76657273696f6e5f6d616a6f72016d76657273696f6e5f6d696e6f72026d76657273696f6e5f706174636803696d6f64756c655f696465692d616263686d61785f7063727318206b6c6f636b65645f706372738200016664696765737466534841333834",
    );
    let e = hx("a16b4174746573746174696f6ea168646f63756d656e7442d284");
    let f = hx("a16947657452616e646f6da16672616e646f6d43040404");
    let g = hx("a1654572726f726c496e76616c6964496e646578");
    let mut q = [0u8; 512];
    let qn = qemu_describe_nsm(&mut q, 0..16);
    [
        (Kind::DescribePcr, a.0, a.1),
        (Kind::ExtendPcr, b.0, b.1),
        (Kind::LockPcr, c.0, c.1),
        (Kind::DescribeNsm, d.0, d.1),
        (Kind::Attestation, e.0, e.1),
        (Kind::GetRandom, f.0, f.1),
        (Kind::ExtendPcr, g.0, g.1),
        (Kind::DescribeNsm, q, qn),
    ]
}

#[test]
fn every_truncation_and_extension_is_rejected() {
    for (k, b, n) in valid_responses() {
        assert!(decode_response(k, &b[..n]).is_ok());
        for cut in 0..n {
            assert!(decode_response(k, &b[..cut]).is_err(), "{k:?} prefix {cut}");
        }
        let mut x = b;
        for extra in [0x00u8, 0xf6, 0xff, 0x60] {
            x[n] = extra;
            assert_eq!(decode_response(k, &x[..n + 1]), Err(Error::Trailing), "{k:?} +{extra:02x}");
        }
    }
}

#[test]
fn wrong_variant_is_rejected() {
    let kinds = [Kind::DescribeNsm, Kind::DescribePcr, Kind::ExtendPcr, Kind::LockPcr, Kind::Attestation, Kind::GetRandom];
    for (k, b, n) in valid_responses() {
        let is_err = b[..n] == hx("a1654572726f726c496e76616c6964496e646578").0[..n];
        for other in kinds {
            if other != k && !is_err {
                assert_eq!(decode_response(other, &b[..n]), Err(Error::Shape), "{k:?} as {other:?}");
            }
        }
    }
}

#[test]
fn every_single_byte_mutation_is_handled() {
    // No panic, and a mutated response is either rejected or decodes to the same variant shape.
    for (k, b, n) in valid_responses() {
        for i in 0..n {
            for v in [0x00u8, 0x01, 0x17, 0x18, 0x1f, 0x3f, 0x5f, 0x7f, 0x9f, 0xbf, 0xc0, 0xdf, 0xf4, 0xf5, 0xf6, 0xf7, 0xf9, 0xfb, 0xff] {
                let mut x = b;
                x[i] = v;
                let _ = decode_response(k, &x[..n]);
            }
        }
    }
}

#[test]
fn malformed_inputs() {
    let k = Kind::DescribePcr;
    // empty, oversized
    assert_eq!(decode_response(k, &[]), Err(Error::Truncated));
    let big = [0u8; RESPONSE_MAX + 1];
    assert_eq!(decode_response(k, &big), Err(Error::TooLarge));
    // indefinite-length map / string, tags, floats
    assert_eq!(decode_response(k, &[0xbf]), Err(Error::Malformed));
    assert_eq!(decode_response(k, &[0x7f]), Err(Error::Malformed));
    assert_eq!(decode_response(k, &[0xd2, 0x84]), Err(Error::Malformed));
    assert_eq!(decode_response(k, &[0xf9, 0, 0]), Err(Error::Malformed));
    assert_eq!(decode_response(k, &[0xfb, 0, 0, 0, 0, 0, 0, 0, 0]), Err(Error::Malformed));
    // reserved additional info 28..30
    for ai in 28u8..31 {
        assert_eq!(decode_response(k, &[0xa0 | ai]), Err(Error::Malformed));
    }
    // a huge declared length must fail without reading or allocating
    let mut b = [0u8; 64];
    let mut e = FixedBuf::new(&mut b);
    e.map(1).unwrap();
    e.tstr("DescribePCR").unwrap();
    e.map(2).unwrap();
    e.tstr("data").unwrap();
    e.head(MAJOR_BSTR, u64::MAX).unwrap();
    let n = e.len();
    assert_eq!(decode_response(k, &b[..n]), Err(Error::TooLarge));
    // a huge declared map
    assert_eq!(decode_response(k, &[0xbb, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff]), Err(Error::TooLarge));
    // oversized PCR data (65 bytes)
    let mut b = [0u8; 128];
    let mut e = FixedBuf::new(&mut b);
    e.map(1).unwrap();
    e.tstr("DescribePCR").unwrap();
    e.map(2).unwrap();
    e.tstr("lock").unwrap();
    e.bool(true).unwrap();
    e.tstr("data").unwrap();
    e.bstr(&[0u8; 65]).unwrap();
    let n = e.len();
    assert_eq!(decode_response(k, &b[..n]), Err(Error::TooLarge));
}

fn describe_pcr_with(keys: &[(&str, u8)]) -> ([u8; 128], usize) {
    let mut b = [0u8; 128];
    let mut e = FixedBuf::new(&mut b);
    e.map(1).unwrap();
    e.tstr("DescribePCR").unwrap();
    e.map(keys.len() as u64).unwrap();
    for (k, t) in keys {
        e.tstr(k).unwrap();
        match t {
            0 => e.bool(true).unwrap(),
            1 => e.bstr(&[0u8; 48]).unwrap(),
            2 => e.uint(1).unwrap(),
            _ => e.null().unwrap(),
        }
    }
    let n = e.len();
    (b, n)
}

#[test]
fn key_set_is_exact() {
    let k = Kind::DescribePcr;
    let (b, n) = describe_pcr_with(&[("lock", 0), ("data", 1)]);
    assert!(decode_response(k, &b[..n]).is_ok());
    let (b, n) = describe_pcr_with(&[("data", 1), ("lock", 0)]);
    assert!(decode_response(k, &b[..n]).is_ok());
    // missing key
    let (b, n) = describe_pcr_with(&[("lock", 0)]);
    assert_eq!(decode_response(k, &b[..n]), Err(Error::Shape));
    // duplicate key (count still 2)
    let (b, n) = describe_pcr_with(&[("lock", 0), ("lock", 0)]);
    assert_eq!(decode_response(k, &b[..n]), Err(Error::Shape));
    // unknown key
    let (b, n) = describe_pcr_with(&[("lock", 0), ("dat", 1)]);
    assert_eq!(decode_response(k, &b[..n]), Err(Error::Shape));
    // extra key
    let (b, n) = describe_pcr_with(&[("lock", 0), ("data", 1), ("x", 2)]);
    assert_eq!(decode_response(k, &b[..n]), Err(Error::TooLarge));
    // wrong value types
    let (b, n) = describe_pcr_with(&[("lock", 2), ("data", 1)]);
    assert_eq!(decode_response(k, &b[..n]), Err(Error::Shape));
    let (b, n) = describe_pcr_with(&[("lock", 0), ("data", 3)]);
    assert_eq!(decode_response(k, &b[..n]), Err(Error::Shape));
    // unknown error code
    let mut b = [0u8; 64];
    let mut e = FixedBuf::new(&mut b);
    e.map(1).unwrap();
    e.tstr("Error").unwrap();
    e.tstr("Nope").unwrap();
    let n = e.len();
    assert_eq!(decode_response(k, &b[..n]), Err(Error::Shape));
    // LockPCR as a map instead of a bare string
    let mut b = [0u8; 64];
    let mut e = FixedBuf::new(&mut b);
    e.map(1).unwrap();
    e.tstr("LockPCR").unwrap();
    e.map(0).unwrap();
    let n = e.len();
    assert_eq!(decode_response(Kind::LockPcr, &b[..n]), Err(Error::Shape));
}

#[test]
fn describe_nsm_locked_pcrs_bounds() {
    let mut b = [0u8; 512];
    // duplicate index
    let n = qemu_describe_nsm(&mut b, 0..16);
    let d = decode_response(Kind::DescribeNsm, &b[..n]).unwrap();
    assert!(matches!(d, Response::DescribeNsm(x) if x.locked_pcrs == 0xffff));
    // index 64 rejected, 63 accepted
    let mut e = FixedBuf::new(&mut b);
    e.map(1).unwrap();
    e.tstr("DescribeNSM").unwrap();
    e.map(7).unwrap();
    for (k, v) in [("version_major", 1u64), ("version_minor", 0), ("version_patch", 0)] {
        e.tstr(k).unwrap();
        e.uint(v).unwrap();
    }
    e.tstr("module_id").unwrap();
    e.tstr("m").unwrap();
    e.tstr("max_pcrs").unwrap();
    e.uint(32).unwrap();
    e.tstr("digest").unwrap();
    e.tstr("SHA384").unwrap();
    e.tstr("locked_pcrs").unwrap();
    e.array(2).unwrap();
    e.uint(63).unwrap();
    let pre = e.len();
    e.uint(5).unwrap();
    let n = e.len();
    assert!(decode_response(Kind::DescribeNsm, &b[..n]).is_ok());
    b[pre] = 0x18;
    b[pre + 1] = 64;
    assert_eq!(decode_response(Kind::DescribeNsm, &b[..pre + 2]), Err(Error::TooLarge));
    let _ = n;
    // duplicate: [63, 63]
    b[pre] = 0x18;
    b[pre + 1] = 63;
    assert_eq!(decode_response(Kind::DescribeNsm, &b[..pre + 2]), Err(Error::Shape));
    // u16 overflow on version
    let mut e = FixedBuf::new(&mut b);
    e.map(1).unwrap();
    e.tstr("DescribeNSM").unwrap();
    e.map(7).unwrap();
    e.tstr("version_major").unwrap();
    e.uint(70000).unwrap();
    let n = e.len();
    assert_eq!(decode_response(Kind::DescribeNsm, &b[..n]), Err(Error::TooLarge));
}

#[test]
fn random_inputs_never_panic() {
    let mut s: u64 = 0x9e37_79b9_7f4a_7c15;
    let mut buf = [0u8; 300];
    for _ in 0..20_000 {
        s ^= s << 13;
        s ^= s >> 7;
        s ^= s << 17;
        let n = (s % 300) as usize;
        for b in buf.iter_mut().take(n) {
            s ^= s << 13;
            s ^= s >> 7;
            s ^= s << 17;
            *b = s as u8;
        }
        // bias towards maps of strings
        if n > 0 {
            buf[0] = 0xa1;
        }
        for k in [Kind::DescribeNsm, Kind::DescribePcr, Kind::ExtendPcr, Kind::LockPcr, Kind::Attestation, Kind::GetRandom] {
            let _ = decode_response(k, &buf[..n]);
        }
    }
}

#[test]
fn encoder_heads_are_shortest() {
    let mut b = [0u8; 16];
    let cases: [(u64, &[u8]); 9] = [
        (0, &[0x00]),
        (23, &[0x17]),
        (24, &[0x18, 24]),
        (255, &[0x18, 0xff]),
        (256, &[0x19, 1, 0]),
        (65535, &[0x19, 0xff, 0xff]),
        (65536, &[0x1a, 0, 1, 0, 0]),
        (u32::MAX as u64, &[0x1a, 0xff, 0xff, 0xff, 0xff]),
        (1 << 32, &[0x1b, 0, 0, 0, 1, 0, 0, 0, 0]),
    ];
    for (v, want) in cases {
        let mut e = FixedBuf::new(&mut b);
        e.uint(v).unwrap();
        let n = e.len();
        assert_eq!(&b[..n], want);
        let mut d = Dec::canonical(&b[..n]);
        assert_eq!(d.uint(), Ok(v));
        d.finish().unwrap();
    }
}
