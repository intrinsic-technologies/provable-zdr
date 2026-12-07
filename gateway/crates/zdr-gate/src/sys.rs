use core::arch::asm;
pub type R<T = ()> = Result<T, ()>;
pub const CLOEXEC: usize = 0x80000;

// Keep the immediate beside the instruction so each site has one auditable number.
#[inline(never)]
pub unsafe fn call<const N: usize>(
    a: usize,
    b: usize,
    c: usize,
    d: usize,
    e: usize,
    f: usize,
) -> isize {
    let rc: isize;
    unsafe {
        asm!("mov eax, {nr}", "syscall", nr=const N, lateout("rax")rc,
        in("rdi")a,in("rsi")b,in("rdx")c,in("r10")d,in("r8")e,in("r9")f,
        lateout("rcx")_,lateout("r11")_,options(nostack))
    };
    rc
}
pub unsafe fn invoke<const N: usize, const A: usize>(args: [usize; A]) -> isize {
    let mut all = [0; 6];
    all[..A].copy_from_slice(&args);
    unsafe { call::<N>(all[0], all[1], all[2], all[3], all[4], all[5]) }
}
macro_rules! sc {
    ($n:literal $(,$arg:expr)* $(,)?) => {{
        unsafe { $crate::sys::invoke::<$n,_>([$($arg as usize,)*]) }
    }}
}
pub(crate) use sc;
pub fn ok(n: isize) -> R<usize> {
    usize::try_from(n).map_err(|_| ())
}
pub fn close(fd: usize) -> R {
    ok(sc!(3, fd)).map(|_| ())
}
pub fn close_fd(slot: &mut i32) -> R {
    let fd = core::mem::replace(slot, -1);
    if fd >= 0 { close(fd as usize) } else { Ok(()) }
}
pub fn write_once(fd: usize, bytes: &[u8]) -> R {
    write_checked(fd, bytes, bytes.len())
}
pub(super) fn write_checked(fd: usize, bytes: &[u8], expected: usize) -> R {
    if sc!(1, fd, bytes.as_ptr(), bytes.len()) == expected as isize {
        Ok(())
    } else {
        Err(())
    }
}
// Keep the open flags and mode immediately before SYS_open for the release census.
#[inline(never)]
pub fn open_once<const FLAGS: usize, const MODE: usize>(path: *const core::ffi::c_char) -> isize {
    let rc: isize;
    unsafe {
        asm!("mov esi,{flags}", "mov edx,{mode}", "mov eax,2","syscall",
        flags=const FLAGS, mode=const MODE, in("rdi")path,lateout("rsi")_,lateout("rdx")_,
        lateout("rax")rc,lateout("rcx")_,lateout("r11")_,options(nostack));
    }
    rc
}
pub fn open<const FLAGS: usize, const MODE: usize>(path: *const core::ffi::c_char) -> R<i32> {
    loop {
        let rc = open_once::<FLAGS, MODE>(path);
        if rc != -4 {
            return ok(rc).and_then(|fd| i32::try_from(fd).map_err(|_| ()));
        }
    }
}
pub fn write(fd: usize, mut s: &[u8]) -> R {
    while !s.is_empty() {
        let rc = sc!(1, fd, s.as_ptr(), s.len());
        if rc == -4 {
            continue;
        }
        let n = ok(rc)?;
        if n == 0 {
            return Err(());
        }
        s = s.get(n..).ok_or(())?;
    }
    Ok(())
}
pub fn read(fd: usize, s: &mut [u8]) -> R<usize> {
    loop {
        let n = sc!(0, fd, s.as_mut_ptr(), s.len());
        if n != -4 {
            return ok(n).and_then(|n| if n <= s.len() { Ok(n) } else { Err(()) });
        }
    }
}
pub fn exact(fd: usize, mut s: &mut [u8]) -> R {
    while !s.is_empty() {
        let n = read(fd, s)?;
        if n == 0 {
            return Err(());
        }
        s = &mut s[n..];
    }
    Ok(())
}
pub fn wipe(s: &mut [u8]) {
    for b in s {
        unsafe { core::ptr::write_volatile(b, 0) };
    }
}
