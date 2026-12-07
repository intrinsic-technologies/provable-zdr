//! Byte streams with a deadline, and the AF_VSOCK listener that accepts the gate's one stream (the
//! only use of `libc`).

use std::io::{self, ErrorKind, Read, Write};
use std::mem;
use std::net::TcpStream;
use std::os::fd::{AsRawFd, FromRawFd, OwnedFd};
use std::os::unix::net::UnixStream;
use std::time::{Duration, Instant};

/// A stream whose blocking reads and writes can be bounded.
pub trait Stream: Read + Write {
    fn set_timeouts(&self, d: Duration) -> io::Result<()>;
}

impl Stream for TcpStream {
    fn set_timeouts(&self, d: Duration) -> io::Result<()> {
        self.set_read_timeout(Some(d))?;
        self.set_write_timeout(Some(d))
    }
}

impl Stream for UnixStream {
    fn set_timeouts(&self, d: Duration) -> io::Result<()> {
        self.set_read_timeout(Some(d))?;
        self.set_write_timeout(Some(d))
    }
}

pub fn is_timeout(e: &io::Error) -> bool {
    matches!(e.kind(), ErrorKind::WouldBlock | ErrorKind::TimedOut)
}

/// Time left until `deadline`; a TimedOut error once it has passed.
pub fn remaining(deadline: Instant) -> io::Result<Duration> {
    let d = deadline.saturating_duration_since(Instant::now());
    if d.is_zero() {
        Err(ErrorKind::TimedOut.into())
    } else {
        Ok(d)
    }
}

/// One read that returns by `deadline`. Ok(0) is end of stream.
pub fn read_some<S: Stream + ?Sized>(s: &mut S, buf: &mut [u8], deadline: Instant) -> io::Result<usize> {
    loop {
        s.set_timeouts(remaining(deadline)?)?;
        match s.read(buf) {
            Err(e) if e.kind() == ErrorKind::Interrupted => continue,
            r => return r,
        }
    }
}

pub fn read_full<S: Stream + ?Sized>(s: &mut S, mut buf: &mut [u8], deadline: Instant) -> io::Result<()> {
    while !buf.is_empty() {
        match read_some(s, buf, deadline)? {
            0 => return Err(ErrorKind::UnexpectedEof.into()),
            n => buf = &mut buf[n..],
        }
    }
    Ok(())
}

pub fn write_full<S: Stream + ?Sized>(s: &mut S, mut buf: &[u8], deadline: Instant) -> io::Result<()> {
    while !buf.is_empty() {
        s.set_timeouts(remaining(deadline)?)?;
        match s.write(buf) {
            Ok(0) => return Err(ErrorKind::WriteZero.into()),
            Ok(n) => buf = &buf[n..],
            Err(e) if e.kind() == ErrorKind::Interrupted => {}
            Err(e) => return Err(e),
        }
    }
    Ok(())
}

/// A connected AF_VSOCK stream socket.
pub struct Vsock(OwnedFd);

fn check(r: libc::c_int) -> io::Result<libc::c_int> {
    if r < 0 {
        Err(io::Error::last_os_error())
    } else {
        Ok(r)
    }
}

impl Vsock {
    /// Bind the parent's gate session port: AF_VSOCK port 5000 on any local CID.
    ///
    /// The relay never listens on port 9000. On a Nitro parent, `nitro-cli run-enclave` binds
    /// CID 3 port 9000 before it starts the enclave and answers the gate's boot heartbeat itself
    /// (nitro-cli v1.5.3 `resource_manager.rs`, `create_enclave`); it fails with "vsock bind
    /// error" if that port is taken. Bind this listener before `run-enclave`: the gate connects
    /// to port 5000 once, right after the heartbeat, and pauses for good if nothing listens.
    pub fn gate_listener() -> io::Result<OwnedFd> {
        Self::listener(5000)
    }

    /// Accept the one gate connection on `listener`, dropping connections from any other CID.
    pub fn accept_gate(listener: &OwnedFd, cid: u32) -> io::Result<Vsock> {
        Self::accept_from(listener, cid)
    }

    fn listener(port: u32) -> io::Result<OwnedFd> {
        // The socket is exclusively owned by the returned descriptor.
        let fd = check(unsafe { libc::socket(libc::AF_VSOCK, libc::SOCK_STREAM | libc::SOCK_CLOEXEC, 0) })?;
        let listener = unsafe { OwnedFd::from_raw_fd(fd) };
        let mut addr: libc::sockaddr_vm = unsafe { mem::zeroed() };
        addr.svm_family = libc::AF_VSOCK as _;
        addr.svm_cid = u32::MAX;
        addr.svm_port = port;
        let size = mem::size_of_val(&addr) as libc::socklen_t;
        check(unsafe { libc::bind(fd, (&addr as *const libc::sockaddr_vm).cast(), size) })?;
        check(unsafe { libc::listen(fd, 1) })?;
        Ok(listener)
    }

    fn accept_from(listener: &OwnedFd, cid: u32) -> io::Result<Vsock> {
        let mut addr: libc::sockaddr_vm = unsafe { mem::zeroed() };
        let size = mem::size_of_val(&addr) as libc::socklen_t;
        loop {
            let mut len = size;
            let peer = check(unsafe {
                libc::accept4(
                    listener.as_raw_fd(),
                    (&mut addr as *mut libc::sockaddr_vm).cast(),
                    &mut len,
                    libc::SOCK_CLOEXEC,
                )
            })?;
            let stream = Vsock(unsafe { OwnedFd::from_raw_fd(peer) });
            if len == size && addr.svm_cid == cid {
                return Ok(stream);
            }
        }
    }

    fn set_timeout(&self, opt: libc::c_int, d: Duration) -> io::Result<()> {
        let mut tv = libc::timeval {
            tv_sec: d.as_secs().min(libc::time_t::MAX as u64) as libc::time_t,
            tv_usec: d.subsec_micros() as libc::suseconds_t,
        };
        if tv.tv_sec == 0 && tv.tv_usec == 0 {
            tv.tv_usec = 1; // zero would mean "no timeout"
        }
        let len = mem::size_of::<libc::timeval>() as libc::socklen_t;
        // SAFETY: tv is a valid timeval of length len for the duration of the call.
        let r = unsafe {
            libc::setsockopt(
                self.0.as_raw_fd(),
                libc::SOL_SOCKET,
                opt,
                (&tv as *const libc::timeval).cast(),
                len,
            )
        };
        check(r).map(drop)
    }
}

impl Stream for Vsock {
    fn set_timeouts(&self, d: Duration) -> io::Result<()> {
        self.set_timeout(libc::SO_RCVTIMEO, d)?;
        self.set_timeout(libc::SO_SNDTIMEO, d)
    }
}

impl Read for Vsock {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        // SAFETY: buf is valid for writes of buf.len() bytes.
        let n = unsafe { libc::recv(self.0.as_raw_fd(), buf.as_mut_ptr().cast(), buf.len(), 0) };
        if n < 0 {
            Err(io::Error::last_os_error())
        } else {
            Ok(n as usize)
        }
    }
}

impl Write for Vsock {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        // SAFETY: buf is valid for reads of buf.len() bytes. MSG_NOSIGNAL: no SIGPIPE.
        let n = unsafe { libc::send(self.0.as_raw_fd(), buf.as_ptr().cast(), buf.len(), libc::MSG_NOSIGNAL) };
        if n < 0 {
            Err(io::Error::last_os_error())
        } else {
            Ok(n as usize)
        }
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

/// Duplex socket support for interrupting a weights upload on an early gate FAIL.
pub trait GateSocket: Stream + Send {
    fn duplicate(&self) -> io::Result<Box<dyn GateSocket>>;
    fn disconnect(&self);
}
impl GateSocket for UnixStream {
    fn duplicate(&self) -> io::Result<Box<dyn GateSocket>> {
        Ok(Box::new(self.try_clone()?))
    }
    fn disconnect(&self) {
        let _ = self.shutdown(std::net::Shutdown::Both);
    }
}
impl GateSocket for Vsock {
    fn duplicate(&self) -> io::Result<Box<dyn GateSocket>> {
        Ok(Box::new(Vsock(self.0.try_clone()?)))
    }
    fn disconnect(&self) {
        // SAFETY: the owned descriptor is live for the duration of shutdown.
        unsafe {
            libc::shutdown(self.0.as_raw_fd(), libc::SHUT_RDWR);
        }
    }
}
