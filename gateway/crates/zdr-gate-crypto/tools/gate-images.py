#!/usr/bin/env python3
"""Build and package the three crypto program images from the sources in gateway/crypto/."""
import hashlib
import importlib.util
import json
import os
import re
from pathlib import Path
import shutil
import subprocess as sp
import sys
import tomllib

GATEWAY = Path(__file__).resolve().parents[3]
CRYPTO = GATEWAY / "crypto"
RECORD = CRYPTO / "images.json"
# The P256 code and read-only data that the proofs embed.
SNAPSHOTS = GATEWAY.parent / "proofs/P256/Spec/Program/Extracted"
IMAGES = [
    ("P256", "p256", "0.14.0", ["p256_secret_key_from_bytes", "p256_secret_key_public_key",
     "p256_public_key_from_sec1_bytes", "p256_ecdh_diffie_hellman"]),
    ("Hkdf", "hkdf", "0.13.0", ["hkdf_sha256_extract", "hkdf_sha256_expand"]),
    ("AesGcm", "aes-gcm", "0.11.1", ["aes128gcm_encrypt_in_place", "aes128gcm_decrypt_in_place"]),
]

def main():
    dest = Path(sys.argv[1]).resolve()
    dest.mkdir(parents=True, exist_ok=True)
    # Lay the sources out in dest the way build_program.py expects them (see its first lines).
    (dest / "scripts").mkdir(exist_ok=True)
    for name in ("build_program.py", "layout.ld"):
        shutil.copyfile(CRYPTO / name, dest / "scripts" / name)
    for name, crate, *_ in IMAGES:
        shutil.copytree(CRYPTO / crate, dest / name / "program", dirs_exist_ok=True,
                        ignore=shutil.ignore_patterns("target"))
    spec = importlib.util.spec_from_file_location("build_program", dest / "scripts/build_program.py")
    upstream = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(upstream)
    os.environ["CARGO_BUILD_JOBS"] = "4"
    asm, layout, manifest = [], [], []
    for index, (name, crate, version, symbols) in enumerate(IMAGES, 1):
        program = dest / name / "program"
        script = program / "layout.ld"
        original_bases = [0x100000, 0x200000, 0x300000]
        bases = original_bases
        if name != "P256":
            bases = [(index << 28) + (i << 24) for i in range(3)]
            source = script if name == "Hkdf" else dest / "scripts/layout.ld"
            ld = source.read_text()
            for old, new in zip(original_bases, bases):
                ld = re.sub(hex(old) + r"\b", hex(new), ld)
            script.write_text(ld)
        entries = tomllib.loads((program / "extraction.toml").read_text())["entries"]
        elf = upstream.build_program(program, program.parent, list(entries.values()))
        table = {row[2]: int(row[0], 16) for line in sp.check_output(["nm", elf], text=True).splitlines()
                 if len(row := line.split()) == 3}
        used = {s: hex(table[s]) for s in symbols}
        layout.extend(f"{s} = {addr};" for s, addr in used.items())
        parts = {}
        for i, section in enumerate(["text", "rodata", "bss"]):
            sec = f".{name}_{section}"
            addr = bases[i]
            if section == "bss":
                # One page for wrapper statics, followed by the P256 caller's arena.
                size = 0x11000 if name == "P256" else 0x1000
                sizes = sp.check_output(["size", "-A", elf], text=True).splitlines()
                assert all(int(row.split()[1]) <= 4096 for row in sizes if row.startswith(".bss "))
                data = bytes(size)
                asm += [f'.section {sec},"aw",@nobits', f'.skip {size}']
            else:
                path = dest / f"{name}-{section}.bin"
                sp.run(["objcopy", "--dump-section", f".{section}={path}", elf, "/dev/null"], check=True)
                data = path.read_bytes()
                if name == "P256" and data != (SNAPSHOTS / f"{section}.bin").read_bytes():
                    raise ValueError(f"{name} {section} differs from the bytes the proofs embed ({SNAPSHOTS})")
                flags = "ax" if section == "text" else "a"
                asm += [f'.section {sec},"{flags}",@progbits', f'.incbin "{path}"']
            assert len(data) <= 1 << 24
            parts[section] = dict(address=hex(addr), size=len(data), sha256=hashlib.sha256(data).hexdigest())
            layout.append(f"{sec} {hex(addr)} : {{ KEEP(*({sec})) }}")
        if name == "P256":
            layout.extend(["p256_bss_start = ADDR(.P256_bss);",
                           "p256_heap_start = p256_bss_start + 0x1000;"])
        manifest.append(dict(crate=crate, version=version, sections=parts, entries=used))
    (dest / "images.ld").write_text("\n".join(layout))
    (dest / "images.S").write_text("\n".join(asm) + '\n.section .note.GNU-stack,"",@progbits\n')
    sp.run(["as", "--64", "images.S", "-o", "images.o"], check=True, cwd=dest)
    actual = dict(revision="vendored", images=manifest)
    if actual != json.loads(RECORD.read_text()):
        raise ValueError(f"built image bytes, addresses or entry points differ from {RECORD}")
    (dest / "crypto-images.json").write_bytes(RECORD.read_bytes())

if __name__ == "__main__":
    main()

