#!/usr/bin/env python3
"""Check the census against small synthetic x86-64 ELFs. They are never run."""

from pathlib import Path
import subprocess
import sys
import tempfile

CENSUS = Path(__file__).resolve().parents[3] / "tools/gate-census.py"
NUMBERS = (
    0,
    1,
    3,
    9,
    16,
    33,
    34,
    34,
    41,
    42,
    57,
    59,
    61,
    62,
    117,
    119,
    228,
    230,
    231,
    293,
    302,
    318,
)
OPENS = (
    (0x80000, 0, "marker"),
    (0x80002, 0, "nsm"),
    (0x800C1, 0o444, "model"),
    (0x80201, 0, "model"),
)


def check(root, case, numbers, opens, expected_error=None):
    source = [".section .text", ".globl _start", "_start:"]
    for nr in numbers:
        source.extend([f"mov ${nr}, %eax", "syscall"])
    for flags, mode, path in opens:
        source.extend(
            [
                f"lea {path}(%rip), %rdi",
                f"mov ${flags}, %esi",
                f"mov ${mode}, %edx",
                "mov $2, %eax",
                "syscall",
            ]
        )
    source.extend(
        [
            ".section .rodata",
            'marker: .asciz "/.zdr-eif"',
            'nsm: .asciz "/dev/nsm"',
            'model: .asciz "/m"',
        ]
    )
    obj, elf = root / "fixture.o", root / "fixture"
    subprocess.run(
        ["as", "--64", "-o", obj], input="\n".join(source) + "\n", text=True, check=True
    )
    subprocess.run(["ld", "-o", elf, obj], check=True)
    result = subprocess.run(
        [sys.executable, CENSUS, elf], capture_output=True, text=True
    )
    if expected_error is None:
        assert result.returncode == 0, result.stderr
    else:
        assert result.returncode != 0 and expected_error in result.stderr, result.stderr
    print(case, "PASS")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        check(root, "valid fixture", NUMBERS, OPENS)
        check(
            root,
            "duplicate pause",
            (*NUMBERS, 34),
            OPENS,
            "unexpected syscall counts: extra Counter({34: 1})",
        )
        check(
            root,
            "fifth open",
            NUMBERS,
            (*OPENS, OPENS[-1]),
            "unexpected syscall counts: extra Counter({2: 1})",
        )
        check(
            root,
            "wrong truncation pathname",
            NUMBERS,
            (*OPENS[:-1], (0x80201, 0, "nsm")),
            "unexpected open path/flags/mode",
        )
