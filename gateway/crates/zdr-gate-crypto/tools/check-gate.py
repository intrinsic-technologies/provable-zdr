#!/usr/bin/env python3
"""Check the linked gate, or the object and linker script supplied to its build."""
import hashlib
import json
from pathlib import Path
import struct
import subprocess
import sys
import tempfile


def require(ok, message):
    if not ok:
        raise ValueError(message)


def verify_elf(path, manifest, mode):
    data = path.read_bytes()
    require(data[:6] == b"\x7fELF\x02\x01" and struct.unpack_from("<HH", data, 16) == (2, 62),
            "expected a fixed-address x86-64 ELF")
    phoff, = struct.unpack_from("<Q", data, 32)
    stride, count = struct.unpack_from("<HH", data, 54)
    headers = [struct.unpack_from("<II6Q", data, phoff + i * stride) for i in range(count)]
    require(all(s[0] not in (2, 3) for s in headers), "dynamic executable")
    require((b"ZDR_GATE_NATIVE_HOOK" in data) == (mode == "test-hooks"), "native hook marker")
    # The gate's layout reserves [1 MiB, 4 MiB) for P256. Check every PT_LOAD,
    # including any gate or orphan sections placed in a gap between images.
    p256 = next(img for img in manifest["images"] if img["crate"] == "p256")
    reserved = sorted((s[3], s[6]) for s in headers if s[0] == 1 and s[6]
                      and s[3] < 0x400000 and s[3] + s[6] > 0x100000)
    expected = sorted((int(p["address"], 16), p["size"]) for p in p256["sections"].values())
    require(reserved == expected, "unexpected PT_LOAD in the P256 address range")
    for image in manifest["images"]:
        for name, part in image["sections"].items():
            addr, size = int(part["address"], 16), part["size"]
            [segment] = [s for s in headers if s[0] == 1 and s[3] < addr + size
                         and addr < s[3] + s[6]]
            _, flags, off, va, _, filesz, memsz, _ = segment
            begin = addr - va
            region = f"{image['crate']} {name}"
            require(0 <= begin and begin + size <= memsz, f"{region}: partial mapping")
            require(flags == {"text": 5, "rodata": 4, "bss": 6}[name], f"{region}: permissions")
            require(filesz <= memsz and off + filesz <= len(data), f"{region}: truncated segment")
            if name == "bss":
                require(begin >= filesz, f"{region}: expected zero-fill")
                content = bytes(size)
            else:
                require(begin + size <= filesz, f"{region}: missing file bytes")
                content = data[off+begin:off+begin+size]
            require(hashlib.sha256(content).hexdigest() == part["sha256"], f"{region}: hash mismatch")


def verify_objects(directory, manifest, scratch):
    # Verify the actual object and absolute entry symbols even on a cache hit.
    with tempfile.TemporaryDirectory(dir=scratch) as tmp:
        elf = Path(tmp) / "linked"
        script = Path(tmp) / "layout.ld"
        script.write_text("SECTIONS { INCLUDE images.ld }\n")
        subprocess.run(["ld", "-L", directory, "-T", script, directory / "images.o", "-o", elf],
                       check=True)
        verify_elf(elf, manifest, "release")
        symbols = {s[2]: int(s[0], 16) for line in subprocess.check_output(["nm", elf], text=True)
                   .splitlines() if len(s := line.split()) == 3}
        require(symbols.get("p256_bss_start") == 0x300000 and
                symbols.get("p256_heap_start") == 0x301000, "P256 workspace symbols")
        for image in manifest["images"]:
            for name, addr in image["entries"].items():
                require(symbols.get(name) == int(addr, 16), f"{name}: entry address mismatch")


if __name__ == "__main__":
    if sys.argv[1] == "--objects":
        _, _, directory, record, scratch = sys.argv
        verify_objects(Path(directory), json.loads(Path(record).read_text()), scratch)
    else:
        _, elf, record, mode = sys.argv
        verify_elf(Path(elf), json.loads(Path(record).read_text()), mode)
