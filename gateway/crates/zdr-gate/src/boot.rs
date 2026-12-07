#[cfg(not(feature = "test-hooks"))]
use crate::sys::{ok, sc};
use crate::{
    Config,
    sys::{self, R},
};
#[cfg(not(feature = "test-hooks"))]
fn connect(port: u32) -> R<usize> {
    let fd = ok(sc!(41, 40, 1 | sys::CLOEXEC, 0))?;
    let addr = [40u32, port, 3, 0];
    ok(sc!(42, fd, addr.as_ptr(), 16))?;
    Ok(fd)
}
fn heartbeat(fd: usize) -> R {
    sys::write(fd, &[0xb7])?;
    let mut b = [0];
    sys::exact(fd, &mut b)?;
    if b != [0xb7] {
        return Err(());
    }
    sys::close(fd)
}
#[cfg(not(feature = "test-hooks"))]
pub fn boot(_: *const usize) -> R<Config> {
    let fd = sys::open::<{ sys::CLOEXEC }, 0>(c"/.zdr-eif".as_ptr())? as usize;
    let mut marker = [0; 16];
    sys::exact(fd, &mut marker)?;
    if &marker != b"ZDR-EIF-MARKER\n\0" || sys::read(fd, &mut [0])? != 0 {
        return Err(());
    }
    sys::close(fd)?;
    if sc!(9, 1usize << 47, 4096, 0, 0x100022, usize::MAX, 0) >= 0 {
        return Err(());
    }
    let nsm = sys::open::<{ 2 | sys::CLOEXEC }, 0>(c"/dev/nsm".as_ptr())? as usize;
    heartbeat(connect(9000)?)?;
    let lifetime = if cfg!(feature = "qemu-short") {
        5000
    } else {
        500000
    };
    Ok(Config {
        nsm,
        session: connect(5000)?,
        engine: c"/engine".as_ptr(),
        uid: 65534,
        gid: 65534,
        kill_ms: lifetime - 300,
        reply_ms: lifetime + 200,
    })
}
#[cfg(feature = "test-hooks")]
pub fn boot(sp: *const usize) -> R<Config> {
    use core::ffi::CStr;
    let argc = unsafe { *sp };
    if !(9..=10).contains(&argc) {
        return Err(());
    }
    let ptr = |i: usize| unsafe { *sp.add(1 + i) as *const i8 };
    let arg = |i| unsafe { CStr::from_ptr(ptr(i)) };
    if arg(1) != c"ZDR_GATE_NATIVE_HOOK" {
        return Err(());
    }
    let number = |i| {
        arg(i)
            .to_str()
            .map_err(|_| ())?
            .parse::<usize>()
            .map_err(|_| ())
    };
    heartbeat(number(2)?)?;
    Ok(Config {
        session: number(3)?,
        nsm: number(4)?,
        engine: ptr(5),
        model: ptr(6),
        uid: number(7)?,
        gid: number(8)?,
        fault: if argc == 10 { arg(9).to_bytes() } else { b"" },
        kill_ms: 1500,
        reply_ms: 1570,
    })
}
pub fn attest<'a>(fd: usize, nonce: &[u8], public: &[u8; 65], buf: &'a mut [u8]) -> R<&'a [u8]> {
    let mut req = [0u8; 160];
    let n = nsm_cbor::Request::Attestation {
        user_data: None,
        nonce: Some(nonce),
        public_key: Some(public),
    }
    .encode(&mut req)
    .map_err(|_| ())?;
    #[cfg(not(feature = "test-hooks"))]
    let size = {
        let mut raw = [
            req.as_ptr() as usize,
            n,
            buf.as_mut_ptr() as usize,
            buf.len(),
        ];
        if sc!(16, fd, 0xc0200a00usize, raw.as_mut_ptr()) != 0 {
            return Err(());
        }
        raw[3]
    };
    #[cfg(feature = "test-hooks")]
    let size = {
        sys::write(fd, &req[..n])?;
        let mut size = [0; 4];
        sys::exact(fd, &mut size)?;
        let len = u32::from_be_bytes(size) as usize;
        sys::exact(fd, buf.get_mut(..len).ok_or(())?)?;
        len
    };
    let mut dec = nsm_cbor::Dec::new(buf.get(..size).ok_or(())?);
    let mut parse = || -> nsm_cbor::Result<&[u8]> {
        if dec.map_max(1)? != 1
            || dec.tstr()? != "Attestation"
            || dec.map_max(1)? != 1
            || dec.tstr()? != "document"
        {
            return Err(nsm_cbor::Error::Shape);
        }
        let doc = dec.bstr_max(12288)?;
        dec.finish()?;
        Ok(doc)
    };
    parse().map_err(|_| ())
}
