#![no_std]
#![no_main]
#[cfg(all(feature = "test-hooks", feature = "qemu-short"))]
compile_error!("select one gate variant");
mod boot;
use zdr_gate_crypto as crypto;
mod engine;
mod sys;
use core::{arch::global_asm, ffi::c_char, mem::MaybeUninit};
use sys::{R, ok, sc};

struct Config {
    nsm: usize,
    session: usize,
    #[cfg(feature = "test-hooks")]
    model: *const c_char,
    engine: *const c_char,
    gid: usize,
    uid: usize,
    kill_ms: i64,
    reply_ms: i64,
    #[cfg(feature = "test-hooks")]
    fault: &'static [u8],
}
impl Config {
    fn model_path(&self) -> *const c_char {
        #[cfg(feature = "test-hooks")]
        {
            self.model
        }
        #[cfg(not(feature = "test-hooks"))]
        {
            c"/m".as_ptr()
        }
    }
}
#[cfg(not(feature = "test-hooks"))]
const CHUNKS: u32 = 6829;
#[cfg(not(feature = "test-hooks"))]
const FULL: usize = 1048576;
#[cfg(not(feature = "test-hooks"))]
const LAST: usize = 672000;
#[cfg(feature = "test-hooks")]
const CHUNKS: u32 = 2;
#[cfg(feature = "test-hooks")]
const FULL: usize = 512;
#[cfg(feature = "test-hooks")]
const LAST: usize = 256;
const BODY: usize = if FULL > 13881 { FULL + 16 } else { 13881 };
const REQ: &[u8] = b"zdr-gate/v1 req";
const REP: &[u8] = b"zdr-gate/v1 rep";
struct Session {
    state: u8,
    sk: MaybeUninit<crypto::SecretKey>,
    weights: [u8; 16],
    keys: crypto::SessionKeys,
    chunk: u32,
    counter: u64,
    file: i32,
    launch: engine::Request,
    reply_at: [i64; 2],
    body: [u8; BODY],
    reply: [u8; 16 + engine::FRAME + 16],
    response: [u8; 12288],
}
static mut SESSION: MaybeUninit<Session> = MaybeUninit::zeroed();
static mut CONFIG: MaybeUninit<Config> = MaybeUninit::uninit();

fn nonce(domain: u32, i: u64) -> [u8; 12] {
    let mut out = [0; 12];
    out[..4].copy_from_slice(&domain.to_be_bytes());
    out[4..].copy_from_slice(&i.to_be_bytes());
    out
}
fn header_ok(chunk: &[u8]) -> bool {
    #[cfg(feature = "test-hooks")]
    {
        chunk[..256] == [0x5a; 256]
    }
    #[cfg(not(feature = "test-hooks"))]
    {
        let mut header = [0; 256];
        for (i, v) in [0x616b3432u32, 2, 4096, 11008, 32, 32, 32, 32000, 4096]
            .into_iter()
            .enumerate()
        {
            header[i * 4..i * 4 + 4].copy_from_slice(&v.to_le_bytes());
        }
        header[37] = 64;
        chunk[..256] == header
    }
}
impl Session {
    // Split execution at erasure boundaries. Only a public length/status
    // returns in RAX. Every input/output object crossing a boundary is static.
    fn phase(&mut self, c: &Config, op: u32, n: usize) -> R<usize> {
        ok(unsafe { record_phase(self, c, op, n) })
    }

    fn attest(&mut self, c: &Config) -> R<usize> {
        let mut seed = [0; 32];
        for _ in 0..8 {
            if sc!(318, seed.as_mut_ptr(), 32, 0) != 32 {
                return Err(());
            }
            let pair = crypto::keypair(&seed);
            sys::wipe(&mut seed);
            if let Some((sk, pk)) = pair {
                self.sk.write(sk);
                self.state = 1;
                let doc = boot::attest(c.nsm, &self.body[..32], &pk, &mut self.response)?;
                let n = doc.len();
                self.reply[8..8 + n].copy_from_slice(doc);
                sys::wipe(&mut self.response);
                return Ok(n);
            }
        }
        Err(())
    }
    fn prepare(&mut self, kind: u8, n: usize) {
        self.reply[..3].copy_from_slice(b"ZG1");
        self.reply[3] = kind;
        self.reply[4..8].copy_from_slice(&(n as u32).to_be_bytes());
    }
    fn send(&self, c: &Config, n: usize) -> R {
        let bytes = &self.reply[..8 + n];
        #[cfg(feature = "test-hooks")]
        {
            let kind = bytes[3];
            if (kind == 0x85 && c.fault == b"cut-ready") || (kind == 0x82 && c.fault == b"cut-rep")
            {
                // Let the peer close its receive half after seeing the header.
                sys::write_once(c.session, &bytes[..8])?;
                sys::exact(c.nsm, &mut [0])?;
                return sys::write_once(c.session, &bytes[8..]);
            }
            if kind == 0x85 && c.fault == b"short-ready" {
                return sys::write_checked(c.session, &bytes[..8], bytes.len());
            }
        }
        sys::write_once(c.session, bytes)
    }
    fn fail(&mut self, c: &Config) -> R {
        self.prepare(0x84, 0);
        self.send(c, 0)
    }
    fn load(&mut self) -> R {
        let sk = unsafe { self.sk.assume_init_mut() };
        let result = crypto::open_load(
            sk,
            self.body[..65].try_into().unwrap(),
            self.body[65..97].try_into().unwrap(),
        );
        crypto::zeroize_secret(sk);
        (self.weights, self.keys) = result.ok_or(())?;
        Ok(())
    }
    fn weight(&mut self, n: usize) -> R {
        let body = &mut self.body[..n];
        if !crypto::gcm_open(
            &self.weights,
            &nonce(0, self.chunk.into()),
            b"zdr-w/v1",
            body,
        ) {
            return Err(());
        }
        let plain = &body[..n - 16];
        if self.chunk == 0 && !header_ok(plain) {
            return Err(());
        }
        sys::write(self.file as usize, plain)?;
        self.chunk += 1;
        if self.chunk == CHUNKS {
            sys::wipe(&mut self.weights);
            sys::close_fd(&mut self.file)?;
            self.state = 3;
        }
        Ok(())
    }
    fn decrypt(&mut self, end: bool, n: usize) -> R {
        let aad = if end { b"zdr-gate/v1 end" } else { REQ };
        if self.body[..8] != self.counter.to_be_bytes()
            || !crypto::gcm_open(
                &self.keys.k_req,
                &nonce(end as u32, self.counter),
                aad,
                &mut self.body[8..n],
            )
            || (end && &self.body[8..11] != b"END")
        {
            return Err(());
        }
        Ok(())
    }
    fn run_and_seal(&mut self, c: &Config) -> R {
        self.reply_at = self.launch.run(
            c,
            &self.body[8..1032],
            &mut self.reply[16..16 + engine::FRAME],
        )?;
        self.prepare(0x82, 8 + engine::FRAME + 16);
        self.reply[8..16].copy_from_slice(&self.counter.to_be_bytes());
        crypto::gcm_seal(
            &self.keys.k_rep,
            &nonce(0, self.counter),
            REP,
            &mut self.reply[16..],
            engine::FRAME,
        );
        Ok(())
    }
    fn dispatch(&mut self, c: &Config, op: u32, n: usize) -> R<usize> {
        match op {
            1 => return self.attest(c),
            4 => self.load()?,
            3 => self.weight(n)?,
            2 | 6 => self.decrypt(op == 6, n)?,
            0x82 => self.run_and_seal(c)?,
            0x85 => {
                self.prepare(0x85, 21);
                self.reply[8..13].copy_from_slice(b"READY");
                crypto::gcm_seal(
                    &self.keys.k_rep,
                    &[255; 12],
                    b"zdr-gate/v1 ready",
                    &mut self.reply[8..29],
                    5,
                );
            }
            _ => return Err(()),
        }
        Ok(0)
    }
    fn process(&mut self, c: &Config, kind: u8, n: usize) -> R {
        match (self.state, kind) {
            (0, 1) => {
                let len = self.phase(c, 1, n)?;
                self.prepare(0x81, len);
                self.send(c, len)
            }
            (1, 4) => {
                // The production gate has root's DAC override when truncating
                // the 0444 file. The unprivileged native owner needs write permission.
                const MODE: usize = if cfg!(feature = "test-hooks") {
                    0o644
                } else {
                    0o444
                };
                let result = self.phase(c, 4, n).and_then(|_| {
                    sys::open::<{ 1 | 64 | 128 | sys::CLOEXEC }, MODE>(c.model_path())
                });
                match result {
                    Ok(fd) => {
                        self.file = fd;
                        self.state = 2;
                        Ok(())
                    }
                    Err(()) => {
                        self.fail(c)?;
                        Err(())
                    }
                }
            }
            (2, 3) => {
                let decrypted = self.phase(c, 3, n);
                sys::wipe(&mut self.body[..n]);
                if decrypted.is_err() {
                    self.fail(c)?;
                    return Err(());
                }
                if self.state == 3 {
                    self.phase(c, 0x85, 0)?;
                    self.send(c, 21)?;
                }
                Ok(())
            }
            (3, 2 | 6) => {
                if self.phase(c, kind.into(), n).is_err() {
                    sys::wipe(&mut self.body[..n]);
                    return self.fail(c);
                }
                if kind == 6 {
                    return Err(());
                }
                self.phase(c, 0x82, 0)?;
                sys::wipe(&mut self.body[..n]);
                engine::sleep_until(self.reply_at)?;
                self.send(c, 8 + engine::FRAME + 16)?;
                self.counter = self.counter.checked_add(1).ok_or(())?;
                Ok(())
            }
            _ => self.fail(c),
        }
    }
    fn step(&mut self, c: &Config) -> R {
        let mut h = [0; 8];
        sys::exact(c.session, &mut h)?;
        let n = u32::from_be_bytes(h[4..].try_into().unwrap()) as usize;
        let kind = h[3];
        if &h[..3] != b"ZG1"
            || !match kind {
                1 => n == 32,
                4 => n == 97,
                3 if self.state == 2 => {
                    n == 16 + if self.chunk == CHUNKS - 1 { LAST } else { FULL }
                }
                3 => n == FULL + 16 || n == LAST + 16,
                2 => n == 1048,
                6 => n == 27,
                0x81 => n <= 12288,
                0x85 => n == 21,
                0x82 => n == 13881,
                0x84 => n == 0,
                _ => false,
            }
        {
            return Err(());
        }
        sys::exact(c.session, &mut self.body[..n])?;
        self.process(c, kind, n)?;
        sys::wipe(&mut self.reply);
        sys::wipe(&mut self.body[..n]);
        Ok(())
    }
}
#[allow(improper_ctypes)]
unsafe extern "C" {
    fn record_phase(state: *mut Session, c: *const Config, op: u32, n: usize) -> isize;
    fn gate_stop() -> !;
}
#[unsafe(no_mangle)]
unsafe extern "C" fn gate_phase(state: *mut Session, c: *const Config, op: u32, n: usize) -> isize {
    unsafe { (*state).dispatch(&*c, op, n) }.map_or(-1, |n| n as isize)
}

// All control and crypto/engine frames are on separate, fixed low stacks.
// gate_stop can abandon either stack at any depth, including on panic.
global_asm!(
    r#"
.section .bss.stack,"aw",@nobits
.balign 16
gate_stack: .skip 262144
gate_top:
.skip 16384
control_top:
.skip 8192
cleanup_top:
.section .text.start,"ax"
.global _start
_start:
    mov rdi,rsp
    lea rsp,[rip+control_top]
    call gate_main
    jmp gate_stop
.global record_phase
record_phase:
    push r12
    mov r12,rsp
    lea rsp,[rip+gate_top]
    call gate_phase
    mov rsp,r12
    pop r12
    mov r11,rax
    lea rdi,[rip+gate_stack]
    mov ecx,32768
    xor eax,eax
    rep stosq
    call wipe_images
    mov rax,r11
    ret
.macro wipe_range first,last
    lea rdi,[rip+\first]
    lea rcx,[rip+\last]
    sub rcx,rdi
    rep stosb
.endm
wipe_images:
    xor eax,eax
    wipe_range p256_bss_start,gate_p256_scratch_end
    wipe_range hkdf_bss_start,hkdf_bss_end
    wipe_range aes_bss_start,aes_bss_end
    ret
.global gate_stop
gate_stop:
    lea rsp,[rip+cleanup_top]
    call gate_cleanup
    call wipe_images
    xor eax,eax
    wipe_range gate_bss_start,gate_bss_end
1:  mov eax,34
    syscall
    jmp 1b
"#
);
static mut ACTIVE: bool = false;
static mut CHILD: bool = false;
#[unsafe(no_mangle)]
extern "C" fn gate_main(sp: *const usize) {
    let Ok(c) = boot::boot(sp) else { return };
    unsafe {
        (&raw mut CONFIG).write(MaybeUninit::new(c));
        let state = &mut *(&raw mut SESSION).cast::<Session>();
        state.file = -1;
        state.launch = engine::Request::EMPTY;
        ACTIVE = true;
        let c = &*(&raw const CONFIG).cast::<Config>();
        while state.step(c).is_ok() {}
    }
}
#[unsafe(no_mangle)]
extern "C" fn gate_cleanup() {
    let model = unsafe {
        if CHILD {
            return;
        }
        if ACTIVE {
            let state = &mut *(&raw mut SESSION).cast::<Session>();
            let _ = state.launch.cleanup();
            let _ = sys::close_fd(&mut state.file);
            if state.state == 1 {
                crypto::zeroize_secret(state.sk.assume_init_mut());
            }
            crypto::zeroize_keys(&mut state.keys);
            (*(&raw const CONFIG).cast::<Config>()).model_path()
        } else {
            #[cfg(feature = "test-hooks")]
            {
                return;
            }
            #[cfg(not(feature = "test-hooks"))]
            {
                c"/m".as_ptr()
            }
        }
    };
    #[cfg(feature = "test-hooks")]
    let mut fail_once =
        unsafe { (*(&raw const CONFIG).cast::<Config>()).fault } == b"truncate-retry";
    loop {
        #[cfg(feature = "test-hooks")]
        let rc = if core::mem::take(&mut fail_once) {
            -12
        } else {
            sys::open_once::<{ 1 | 512 | sys::CLOEXEC }, 0>(model)
        };
        #[cfg(not(feature = "test-hooks"))]
        let rc = sys::open_once::<{ 1 | 512 | sys::CLOEXEC }, 0>(model);
        if rc >= 0 {
            let _ = sys::close(rc as usize);
            break;
        }
        if rc == -2 {
            break;
        }
        // Relative CLOCK_MONOTONIC sleep. Finish the requested interval
        // across interruptions before retrying the truncating open.
        let mut interval = [1i64, 0];
        loop {
            let mut remaining = [0i64; 2];
            match sc!(230, 1, 0, interval.as_ptr(), remaining.as_mut_ptr()) {
                0 => break,
                -4 => interval = remaining,
                _ => interval = [1, 0],
            }
        }
    }
}
#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! {
    unsafe { gate_stop() }
}
