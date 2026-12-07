//! SysV ABI of the pinned program images. The linker binds these symbols to absolute entries.
#![no_std]

//! The gate links images.o and includes images.ld inside SECTIONS. Its per-record
//! stack, input slices and static buffers lie below 4 GiB as the machine
//! specifications require. The gate scrubs that stack after every record,
//! including the stack frames left behind by the embedded wrappers.

pub struct SecretKey([u8; 32]);
pub struct SessionKeys {
    pub k_req: [u8; 16],
    pub k_rep: [u8; 16],
}

fn wipe(bytes: &mut [u8]) {
    for byte in bytes {
        unsafe { core::ptr::write_volatile(byte, 0) };
    }
}

pub fn zeroize_secret(sk: &mut SecretKey) {
    wipe(&mut sk.0);
}
pub fn zeroize_keys(keys: &mut SessionKeys) {
    wipe(&mut keys.k_req);
    wipe(&mut keys.k_rep);
}

// Scratch values wipe themselves on every return, including authentication errors.
struct Scratch<const N: usize>([u8; N]);
impl<const N: usize> Drop for Scratch<N> {
    fn drop(&mut self) {
        wipe(&mut self.0);
    }
}

type P256 = unsafe extern "C" fn(
    *const *const u8,
    usize,
    *const usize,
    *mut u8,
    usize,
    *mut u8,
    usize,
) -> u32;
unsafe extern "C" {
    static mut p256_heap_start: u8;
    fn p256_secret_key_from_bytes(
        args: *const *const u8,
        n: usize,
        lens: *const usize,
        out: *mut u8,
        cap: usize,
        heap: *mut u8,
        size: usize,
    ) -> u32;
    fn p256_secret_key_public_key(
        args: *const *const u8,
        n: usize,
        lens: *const usize,
        out: *mut u8,
        cap: usize,
        heap: *mut u8,
        size: usize,
    ) -> u32;
    fn p256_public_key_from_sec1_bytes(
        args: *const *const u8,
        n: usize,
        lens: *const usize,
        out: *mut u8,
        cap: usize,
        heap: *mut u8,
        size: usize,
    ) -> u32;
    fn p256_ecdh_diffie_hellman(
        args: *const *const u8,
        n: usize,
        lens: *const usize,
        out: *mut u8,
        cap: usize,
        heap: *mut u8,
        size: usize,
    ) -> u32;
    fn hkdf_sha256_extract(
        parts: *const *const u8,
        n: usize,
        lens: *const usize,
        salt: *const u8,
        slen: usize,
        prk: *mut u8,
    );
    #[allow(improper_ctypes)]
    fn hkdf_sha256_expand(
        prk: *const u8,
        len: usize,
        info: *const &[u8],
        n: usize,
        out: *mut u8,
        olen: usize,
    ) -> u32;
    fn aes128gcm_encrypt_in_place(
        key: *const u8,
        nonce: *const u8,
        aad: *const u8,
        alen: usize,
        buf: *mut u8,
        len: usize,
        cap: usize,
    ) -> u32;
    fn aes128gcm_decrypt_in_place(
        key: *const u8,
        nonce: *const u8,
        aad: *const u8,
        alen: usize,
        buf: *mut u8,
        len: usize,
    ) -> u32;
}

fn p256<const N: usize, const M: usize>(
    entry: P256,
    args: [&[u8]; N],
    out: &mut [u8; M],
) -> Result<(), ()> {
    let pointers = args.map(|s| s.as_ptr());
    let lengths = args.map(|s| s.len());
    let mut tmp = Scratch([0; 73]);
    // The wrapper resets shared allocator and RNG statics. PID 1 is its
    // single caller, and the fork child never enters crypto.
    let rc = unsafe {
        entry(
            pointers.as_ptr(),
            N,
            lengths.as_ptr(),
            tmp.0.as_mut_ptr(),
            tmp.0.len(),
            &raw mut p256_heap_start,
            0, // All four entries have heapBytes = 0.
        )
    };
    if rc != 0 || tmp.0[..8] != (out.len() as u64).to_le_bytes() {
        return Err(());
    }
    *out = *tmp.0[8..].first_chunk::<M>().ok_or(())?;
    Ok(())
}
pub fn keypair(ikm: &[u8; 32]) -> Option<(SecretKey, [u8; 65])> {
    let mut valid = Scratch([0; 32]);
    p256(p256_secret_key_from_bytes, [ikm], &mut valid.0).ok()?;
    let mut pk = [0; 65];
    p256(p256_secret_key_public_key, [&valid.0], &mut pk).ok()?;
    Some((SecretKey(valid.0), pk))
}

pub fn gcm_open(key: &[u8; 16], nonce: &[u8; 12], aad: &[u8], buf: &mut [u8]) -> bool {
    if buf.len() < 16 {
        return false;
    }
    let rc = unsafe {
        aes128gcm_decrypt_in_place(
            key.as_ptr(),
            nonce.as_ptr(),
            aad.as_ptr(),
            aad.len(),
            buf.as_mut_ptr(),
            buf.len(),
        )
    };
    if rc != 0 {
        wipe(buf);
    }
    rc == 0
}
pub fn gcm_seal(key: &[u8; 16], nonce: &[u8; 12], aad: &[u8], buf: &mut [u8], len: usize) {
    let buf = &mut buf[..len.checked_add(16).expect("GCM ciphertext length overflow")];
    let rc = unsafe {
        aes128gcm_encrypt_in_place(
            key.as_ptr(),
            nonce.as_ptr(),
            aad.as_ptr(),
            aad.len(),
            buf.as_mut_ptr(),
            len,
            buf.len(),
        )
    };
    assert_eq!(rc, 0, "AES-GCM seal failed");
}
const KEM: &[u8] = b"KEM\x00\x10";
const SUITE: &[u8] = b"HPKE\x00\x10\x00\x01\x00\x01";
fn extract(suite: &[u8], salt: &[u8], label: &[u8], ikm: &[u8]) -> Scratch<32> {
    let parts = [b"HPKE-v1".as_slice(), suite, label, ikm];
    let mut out = Scratch([0; 32]);
    unsafe {
        hkdf_sha256_extract(
            parts.map(|s| s.as_ptr()).as_ptr(),
            parts.len(),
            parts.map(|s| s.len()).as_ptr(),
            if salt.is_empty() {
                core::ptr::null()
            } else {
                salt.as_ptr()
            },
            salt.len(),
            out.0.as_mut_ptr(),
        )
    };
    out
}
fn expand<const N: usize>(
    suite: &[u8],
    prk: &[u8; 32],
    label: &[u8],
    info: &[u8],
) -> Result<Scratch<N>, ()> {
    let len = (N as u16).to_be_bytes();
    let parts = [len.as_slice(), b"HPKE-v1", suite, label, info];
    let mut out = Scratch([0; N]);
    let rc = unsafe {
        hkdf_sha256_expand(
            prk.as_ptr(),
            32,
            parts.as_ptr(),
            parts.len(),
            out.0.as_mut_ptr(),
            N,
        )
    };
    if rc == 0 { Ok(out) } else { Err(()) }
}
struct Context {
    key: Scratch<16>,
    nonce: Scratch<12>,
    exporter: Scratch<32>,
}
impl Context {
    fn export<const N: usize>(&self, label: &[u8]) -> Result<Scratch<N>, ()> {
        expand(SUITE, &self.exporter.0, b"sec", label)
    }
}
fn decap(sk: &SecretKey, enc: &[u8; 65]) -> Result<Scratch<32>, ()> {
    if enc[0] != 4 {
        return Err(());
    }
    let mut peer = [0; 65];
    p256(p256_public_key_from_sec1_bytes, [enc], &mut peer)?;
    let mut dh = Scratch([0; 32]);
    p256(p256_ecdh_diffie_hellman, [&sk.0, &peer], &mut dh.0)?;
    let mut pk = [0; 65];
    p256(p256_secret_key_public_key, [&sk.0], &mut pk)?;
    let mut kem_context = [0; 130];
    kem_context[..65].copy_from_slice(enc);
    kem_context[65..].copy_from_slice(&pk);
    let prk = extract(KEM, &[], b"eae_prk", &dh.0);
    expand(KEM, &prk.0, b"shared_secret", &kem_context)
}
fn schedule(shared: &[u8; 32], info: &[u8]) -> Result<Context, ()> {
    let mut ctx = [0; 65]; // mode_base || psk_id_hash || info_hash
    ctx[1..33].copy_from_slice(&extract(SUITE, &[], b"psk_id_hash", &[]).0);
    ctx[33..].copy_from_slice(&extract(SUITE, &[], b"info_hash", info).0);
    let secret = extract(SUITE, shared, b"secret", &[]);
    Ok(Context {
        key: expand(SUITE, &secret.0, b"key", &ctx)?,
        nonce: expand(SUITE, &secret.0, b"base_nonce", &ctx)?,
        exporter: expand(SUITE, &secret.0, b"exp", &ctx)?,
    })
}

pub fn open_load(sk: &SecretKey, enc: &[u8; 65], ct: &[u8; 32]) -> Option<([u8; 16], SessionKeys)> {
    let shared = decap(sk, enc).ok()?;
    let context = schedule(&shared.0, b"zdr-gate/v1").ok()?;
    let mut load = Scratch(*ct);
    if !gcm_open(&context.key.0, &context.nonce.0, &[], &mut load.0) {
        return None;
    }
    let req = context.export::<16>(b"zdr-gate/v1 req").ok()?;
    let rep = context.export::<16>(b"zdr-gate/v1 rep").ok()?;
    Some((
        load.0[..16].try_into().ok()?,
        SessionKeys {
            k_req: req.0,
            k_rep: rep.0,
        },
    ))
}

#[cfg(test)]
mod tests;
