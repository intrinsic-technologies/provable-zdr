# zdr-relay dependencies

zdr-relay runs on the untrusted parent and handles only public data and ciphertext, so
its dependency set is kept to the one crate the standard library cannot replace. Cargo.lock in
this directory pins the exact version and checksum.

| Crate | Version (Cargo.lock) | Why |
|---|---|---|
| `libc` | 0.2.191 | AF_VSOCK. std has no vsock sockets, so `src/stream.rs` calls `socket(AF_VSOCK, SOCK_STREAM \| SOCK_CLOEXEC)`, `bind` with a `sockaddr_vm`, `listen`, `accept4`, `setsockopt(SO_RCVTIMEO / SO_SNDTIMEO)`, `recv` / `send(MSG_NOSIGNAL)` and `shutdown`. One unit test in `src/gate.rs` also uses it, to shrink a socket's send buffer. |

About `libc`: it is the rust-lang project's raw FFI bindings to the platform C library. It
contains declarations, not logic, has no dependencies of its own, and its build script only
sets `cfg` flags for the compiler version. Only its default `std` feature is used.

The standard library covers everything else:

- HTTP server: `std::net::TcpListener` / `TcpStream`. `src/http.rs` finds the end of a request head and
  writes the response; `src/gate.rs` parses the request line and the three headers it needs.
- The gate's stream where there is no vsock (QEMU and the tests): `std::os::unix::net::UnixListener`.
- Concurrency: none between requests. The relay serves one request at a time on the gate's one stream.
  A LOAD adds one scoped `std::thread`, which reads the gate's reply while the chunks are sent.
- Timeouts: `Instant` deadlines applied through the sockets' read and write timeouts.
- The weights store (`std::fs::File`), the operator's termination command (`std::process::Command`),
  the CLI, and the tests (`std::process::Command` again).

Deliberately not used: an HTTP framework or async runtime (the protocol is four fixed endpoints,
one request per connection), a CBOR library (the relay never parses the attestation document), a
logging crate, and a CLI parser.
