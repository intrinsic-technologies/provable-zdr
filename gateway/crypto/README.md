# The gate's crypto images

The gate binary embeds three program images: P-256, HKDF and AES-GCM. Each is a small Rust wrapper
around RustCrypto crates, compiled for bare-metal x86-64 and linked at fixed addresses. This directory
holds everything their build reads, apart from the crates that Cargo fetches from crates.io.

| Path | What it is |
|---|---|
| `p256/`, `hkdf/`, `aes-gcm/` | One wrapper each: its sources, `Cargo.toml`, `Cargo.lock`, compiler flags (`.cargo/config.toml`), toolchain file and entry list (`extraction.toml`). `p256/` and `hkdf/` have their own linker script. |
| `layout.ld` | The default linker script. |
| `build_program.py` | Builds one wrapper and links its ELF. |
| `images.json` | The record of the result: for each image, the address, size and SHA-256 of each section, and the address of each entry the gate calls. |
| `THIRD-PARTY.md` | The crates compiled into the images, and their licenses. |

## Building

```sh
gateway/tools/gate-images.py OUT
```

This builds the three images into OUT. It requires the result to equal `images.json`. It also requires
the P-256 code and read-only data to equal `proofs/P256/Spec/Program/Extracted/text.bin` and
`rodata.bin`, the bytes the proofs embed. `gateway/build-gate.sh` runs it for every gate build.

The build needs Rust 1.98.1 with the `x86_64-unknown-none` target, GNU binutils, Python 3 and access to
crates.io. It needs no other checkout. Each `Cargo.lock` pins every crate by version and checksum.

Only some entries of each wrapper are used. `gate-images.py` names the entries the gate calls, and the
linker drops the rest. HKDF and AES-GCM are linked at other addresses than their own scripts give;
`gate-images.py` rewrites the three base addresses.

## Where the files come from

The wrappers and `layout.ld` are vendored: copied unchanged from the sources of the crypto proofs.
`build_program.py` holds the functions `run` and `build_program` of their `scripts/extract.py`, unchanged,
with the imports and the two path constants they use.

Comments in the copied files name other paths of those sources, such as `scripts/extract.py`. Read
`build_program.py` for that script here.

`"revision": "vendored"` in `images.json` says that the sources are the ones in this directory.
