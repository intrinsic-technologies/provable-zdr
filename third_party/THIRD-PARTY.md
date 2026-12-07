# Third-party code in the committed binaries

Three committed files hold compiled third-party code. This file says which code is in which file
and where its license is.

## `proofs/program/runq.elf` and `proofs/ProvableZdr/Llama2c/Img/load1.bin`

`runq.elf` is `third_party/llama2.c/runq.c`, linked statically. `load1.bin` is the executable
segment of `runq.elf`, so it holds the same code. `engine-llama2c/` is the build.

| Code | Version | License | Where |
|---|---|---|---|
| llama2.c (`runq.c`) | commit `350e04fe35433e6d2941dce5a1f53308f87058eb` | MIT | `third_party/llama2.c/LICENSE`, `third_party/llama2.c/UPSTREAM.md` |
| musl (`libc.a`, `libm.a`, `Scrt1.o`, `crti.o`, `crtn.o`) | 1.2.6 | MIT | `third_party/musl/COPYRIGHT` |
| GCC runtime (`crtbeginS.o`, `crtendS.o`, and what the link takes from `libgcc.a` and `libgcc_eh.a`) | GCC 14.2.0 (Debian `14.2.0-19`) | GPL-3.0-or-later with the GCC Runtime Library Exception 3.1 | see below |

`third_party/musl/COPYRIGHT` is the `COPYRIGHT` file of the musl 1.2.6 release, unchanged. The
release tarball is <https://musl.libc.org/releases/musl-1.2.6.tar.gz>, SHA-256
`d585fd3b613c66151fc3249e8ed44f77020cb5e6c1e635a616d3f9f82460512a`.
`engine-llama2c/build-in-container.sh` checks that hash before it builds.

The GCC Runtime Library Exception lets a program that is compiled with GCC and linked with these
runtime files be distributed under terms of the distributor's choice. Its text is at
<https://www.gnu.org/licenses/gcc-exception-3.1.html>.

## `proofs/program/zdr-gate.elf`

The gate is `gateway/crates/zdr-gate`, a `no_std` Rust program built for `x86_64-unknown-none` with
Rust 1.98.1. These are linked into it:

| Code | Version | License | Where |
|---|---|---|---|
| The RustCrypto crates and their dependencies (the three crypto images) | as in the `Cargo.lock` files under `gateway/crypto/` | each crate's own | `gateway/crypto/THIRD-PARTY.md` lists every crate with its license text |
| Rust's `core` and `compiler_builtins` libraries | Rust 1.98.1 | MIT OR Apache-2.0 | below |

The same crates and libraries are in the six extracted files
`proofs/{P256,Hkdf,AesGcm}/Spec/Program/Extracted/{text,rodata}.bin`, which are sections of
`zdr-gate.elf`.

Rust's libraries are distributed under the MIT license or the Apache License 2.0, at the user's
choice. Copyrights in the Rust project are retained by their contributors. The MIT text of the Rust
project is:

```
Permission is hereby granted, free of charge, to any
person obtaining a copy of this software and associated
documentation files (the "Software"), to deal in the
Software without restriction, including without
limitation the rights to use, copy, modify, merge,
publish, distribute, sublicense, and/or sell copies of
the Software, and to permit persons to whom the Software
is furnished to do so, subject to the following
conditions:

The above copyright notice and this permission notice
shall be included in all copies or substantial portions
of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF
ANY KIND, EXPRESS OR IMPLIED, INCLUDING BUT NOT LIMITED
TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A
PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT
SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY
CLAIM, DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION
OF CONTRACT, TORT OR OTHERWISE, ARISING FROM, OUT OF OR
IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER
DEALINGS IN THE SOFTWARE.
```

The Apache License 2.0 text is in `gateway/crypto/THIRD-PARTY.md` ("Apache License 2.0 text 1").
