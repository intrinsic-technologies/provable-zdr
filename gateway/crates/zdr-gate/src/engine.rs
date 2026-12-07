use crate::Config;
use crate::sys::{self, CLOEXEC, R, ok, sc};
pub const OUTPUT: usize = 13848;
pub const FRAME: usize = 9 + OUTPUT;
fn render(input: &[u8], lines: &mut [u8; 1022]) -> usize {
    let mut n = 0;
    for field in input.chunks_exact(512) {
        let len = usize::from(u16::from_be_bytes([field[0], field[1]])).min(510);
        for &b in &field[2..2 + len] {
            lines[n] = if b == 0 || b == 10 { 32 } else { b };
            n += 1;
        }
        lines[n] = 10;
        n += 1;
    }
    n
}
fn child(cfg: &Config, input: i32, output: i32) -> Result<core::convert::Infallible, u8> {
    #[cfg(feature = "test-hooks")]
    {
        sys::close(cfg.session).map_err(|_| 12)?;
        sys::close(cfg.nsm).map_err(|_| 13)?;
    }
    for (src, dst) in [(input, 0), (output, 1), (output, 2)] {
        // The NSM and session occupy 0 and 1 in production, so no self-dup
        // leaves CLOEXEC set on an engine descriptor.
        if src == dst {
            return Err(dst as u8 + 1);
        }
        ok(sc!(33, src, dst)).map_err(|_| dst as u8 + 1)?;
    }
    ok(sc!(119, cfg.gid, cfg.gid, cfg.gid)).map_err(|_| 4)?;
    ok(sc!(117, cfg.uid, cfg.uid, cfg.uid)).map_err(|_| 5)?;
    for (step, (resource, value)) in [
        (3, 16 << 20),
        (4, 0),
        (7, 5),
        (9, 12u64 << 30),
        (2, 5 << 30),
    ]
    .into_iter()
    .enumerate()
    {
        let limits = [value; 2];
        ok(sc!(302, 0, resource, limits.as_ptr(), 0)).map_err(|_| 6 + step as u8)?;
    }
    let args = [
        c"runq".as_ptr(),
        cfg.model_path(),
        c"-z".as_ptr(),
        c"/t".as_ptr(),
        c"-m".as_ptr(),
        c"chat".as_ptr(),
        c"-t".as_ptr(),
        c"0".as_ptr(),
        c"-s".as_ptr(),
        c"1".as_ptr(),
        c"-n".as_ptr(),
        c"512".as_ptr(),
        core::ptr::null(),
    ];
    sc!(59, cfg.engine, args.as_ptr(), [0usize].as_ptr());
    Err(11)
}
pub fn sleep_until(when: [i64; 2]) -> R {
    loop {
        let r = sc!(230, 1, 1, when.as_ptr(), 0);
        if r != -4 {
            return ok(r).map(|_| ());
        }
    }
}

fn deadlines(cfg: &Config) -> R<[[i64; 2]; 2]> {
    const BILLION: i64 = 1_000_000_000;
    let clock = 1usize;
    #[cfg(feature = "test-hooks")]
    let clock = if cfg.fault == b"clock-error" {
        usize::MAX
    } else {
        clock
    };
    let mut t = [0i64; 2];
    ok(sc!(228, clock, t.as_mut_ptr()))?;
    #[cfg(feature = "test-hooks")]
    match cfg.fault {
        b"seconds-overflow" => t = [i64::MAX, 0],
        b"timer-saturation" => t = [i64::MAX / BILLION, 0],
        b"reply-overflow" => {
            // The kill deadline still fits, but the reply is one ns too late.
            let ns = i64::MAX - cfg.reply_ms * 1_000_000 + 1;
            t = [ns / BILLION, ns % BILLION];
        }
        _ => {}
    }
    if t[0] < 0 || !(0..BILLION).contains(&t[1]) {
        return Err(());
    }
    let start = t[0]
        .checked_mul(BILLION)
        .and_then(|s| s.checked_add(t[1]))
        .ok_or(())?;
    let deadline = |ms: i64| -> R<[i64; 2]> {
        let ns = start
            .checked_add(ms.checked_mul(1_000_000).ok_or(())?)
            .ok_or(())?;
        Ok([ns / BILLION, ns % BILLION])
    };
    Ok([deadline(cfg.kill_ms)?, deadline(cfg.reply_ms)?])
}

// A status copy-out error can follow a successful reap. Surrender ownership
// before wait4, so every result (including EINTR) retires this numeric PID.
fn wait(pid: &mut usize, _copy_error: bool) -> R<i32> {
    let pid = core::mem::take(pid);
    let mut status = 0i32;
    let rc = sc!(61, pid, &mut status as *mut i32, 0, 0);
    #[cfg(feature = "test-hooks")]
    let rc = if _copy_error && rc == pid as isize {
        -14
    } else {
        rc
    };
    if ok(rc)? == pid { Ok(status) } else { Err(()) }
}

// Slots are installed on acquisition and consumed on close. Linux releases
// the descriptor even if close reports a late error.
pub struct Request {
    input: [i32; 2],
    output: [i32; 2],
    status: [i32; 2],
    pid: usize,
}
impl Request {
    pub const EMPTY: Self = Self {
        input: [-1; 2],
        output: [-1; 2],
        status: [-1; 2],
        pid: 0,
    };

    pub fn cleanup(&mut self) -> R {
        let mut result = Ok(());
        if self.pid != 0 {
            let kill = sc!(62, self.pid, 9);
            if kill != 0 && kill != -3 {
                result = Err(());
            }
            if wait(&mut self.pid, false).is_err() {
                result = Err(());
            }
        }
        for fd in self
            .input
            .iter_mut()
            .chain(&mut self.output)
            .chain(&mut self.status)
        {
            if sys::close_fd(fd).is_err() {
                result = Err(());
            }
        }
        result
    }

    fn prepare(&mut self, _cfg: &Config, input: &[u8]) -> R {
        for (_i, pipe) in [&mut self.input, &mut self.output, &mut self.status]
            .into_iter()
            .enumerate()
        {
            let flags = CLOEXEC;
            #[cfg(feature = "test-hooks")]
            let flags = if _i == 1 && _cfg.fault == b"pipe" {
                usize::MAX
            } else {
                flags
            };
            ok(sc!(293, pipe.as_mut_ptr(), flags))?;
        }
        let mut lines = [0; 1022];
        let n = render(input, &mut lines);
        let writer = self.input[1] as usize;
        #[cfg(feature = "test-hooks")]
        let writer = if _cfg.fault == b"lines" {
            usize::MAX
        } else {
            writer
        };
        let written = sys::write(writer, &lines[..n]);
        sys::wipe(&mut lines);
        written?;
        sys::close_fd(&mut self.input[1])
    }

    fn fork(&self, cfg: &Config) -> R<usize> {
        #[cfg(feature = "test-hooks")]
        if cfg.fault == b"fork" {
            return Err(());
        }
        let pid = ok(sc!(57))?;
        if pid != 0 {
            return Ok(pid);
        }
        unsafe {
            crate::CHILD = true;
        }
        let step = match child(cfg, self.input[0], self.output[1]) {
            Err(step) => step,
            Ok(impossible) => match impossible {},
        };
        let fd = self.status[1] as usize;
        #[cfg(feature = "test-hooks")]
        let fd = if cfg.fault == b"status-write" {
            usize::MAX
        } else {
            fd
        };
        if sys::write_once(fd, &[step]).is_err() {
            loop {
                sc!(34);
            }
        }
        loop {
            sc!(231, 127);
        }
    }

    fn collect(&mut self, _cfg: &Config, kill_at: [i64; 2], frame: &mut [u8]) -> R {
        sys::close_fd(&mut self.input[0])?;
        sys::close_fd(&mut self.output[1])?;
        sys::close_fd(&mut self.status[1])?;
        #[cfg(feature = "test-hooks")]
        if _cfg.fault == b"parent-error" {
            return Err(());
        }
        sleep_until(kill_at)?;
        let kill = sc!(62, self.pid, 9);
        if kill != 0 && kill != -3 {
            return Err(());
        }
        #[cfg(feature = "test-hooks")]
        let copy_error = _cfg.fault == b"wait-error";
        #[cfg(not(feature = "test-hooks"))]
        let copy_error = false;
        let status = wait(&mut self.pid, copy_error)?;
        let never_started = sys::read(self.status[0] as usize, &mut [0])? == 1;
        let mut used = 0;
        let mut discarded = 0usize;
        let mut tail = [0; 1024];
        loop {
            let keep = !never_started && used < OUTPUT;
            let dst = if keep {
                &mut frame[9 + used..]
            } else {
                &mut tail[..]
            };
            let n = sys::read(self.output[0] as usize, dst)?;
            if n == 0 {
                break;
            }
            if keep {
                used += n;
            } else {
                discarded = discarded.saturating_add(n);
            }
        }
        if !never_started {
            frame[3] = match status & 127 {
                0 => match (status >> 8) & 255 {
                    0 => b'0',
                    1 => b'1',
                    _ => b'E',
                },
                9 => b'K',
                _ => b'S',
            };
            frame[4] = u8::from(discarded != 0);
            frame[5..9].copy_from_slice(&(used as u32).to_be_bytes());
        }
        Ok(())
    }

    pub fn run(&mut self, cfg: &Config, input: &[u8], frame: &mut [u8]) -> R<[i64; 2]> {
        frame.fill(0);
        frame[..4].copy_from_slice(b"ZR3N");
        // On setup failure use the same clock boundary as on success: the
        // end of the attempted pipe/lines setup, before any fork.
        let prepared = self.prepare(cfg, input);
        let [kill_at, reply_at] = match deadlines(cfg) {
            Ok(times) => times,
            Err(()) => {
                let _ = self.cleanup();
                return Err(());
            }
        };
        let Ok(pid) = prepared.and_then(|()| self.fork(cfg)) else {
            // On Linux close consumes the descriptor even on a late I/O
            // error. No child existed and N is already the complete frame.
            let _ = self.cleanup();
            return Ok(reply_at);
        };
        self.pid = pid;
        let outcome = self.collect(cfg, kill_at, frame);
        self.cleanup()?;
        outcome.map(|()| reply_at)
    }
}
