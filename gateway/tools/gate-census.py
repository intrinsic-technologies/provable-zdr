#!/usr/bin/env python3
"""Check the complete release syscall inventory and print the status report table."""

import re
import subprocess
import sys
from collections import Counter, deque
from pathlib import Path

CALLS = {
    0: "read",
    1: "write",
    2: "open",
    3: "close",
    9: "mmap",
    16: "ioctl",
    33: "dup2",
    34: "pause",
    41: "socket",
    42: "connect",
    57: "fork",
    59: "execve",
    61: "wait4",
    62: "kill",
    117: "setresuid",
    119: "setresgid",
    228: "clock_gettime",
    230: "clock_nanosleep",
    231: "exit_group",
    293: "pipe2",
    302: "prlimit64",
    318: "getrandom",
}
# The release has one site per number except open (four) and pause (two).
EXPECTED = Counter({number: 1 for number in CALLS})
EXPECTED.update({2: 3, 34: 1})
OPEN_RULES = {
    (0x80000, 0, b"/.zdr-eif"): "marker read",
    (0x80002, 0, b"/dev/nsm"): "NSM read/write",
    (0x800C1, 0o444, b"/m"): "exclusive create",
    (0x80201, 0, b"/m"): "terminal truncation",
}


def read_rodata(elf):
    header = subprocess.check_output(["objdump", "-h", "-j", ".rodata", elf], text=True)
    [section] = [
        line.split() for line in header.splitlines() if line.split()[1:2] == [".rodata"]
    ]
    size, va, offset = (int(section[i], 16) for i in (2, 3, 5))
    with elf.open("rb") as stream:
        stream.seek(offset)
        data = stream.read(size)
    if len(data) != size:
        sys.exit("truncated .rodata")
    return va, data


def pathname(insn, next_ip, base, data):
    immediate = re.fullmatch(r"mov\s+\$(0x[0-9a-f]+),%[er]di", insn)
    relative = re.fullmatch(r"lea\s+(-?0x[0-9a-f]+)?\(%rip\),%rdi(?:\s+#.*)?", insn)
    if immediate:
        va = int(immediate[1], 16)
    elif relative:
        va = next_ip + int(relative[1] or "0", 16)
    else:
        sys.exit(f"unknown open pathname instruction: {insn}")
    start = va - base
    if not 0 <= start < len(data):
        sys.exit(f"open pathname outside .rodata: {va:#x}")
    end = data.find(b"\0", start)
    if end < 0:
        sys.exit("unterminated open pathname")
    return data[start:end]


open_sites = []
window = deque(maxlen=4)
path = Path(sys.argv[1])
base, rodata = read_rodata(path)
dump = subprocess.check_output(
    ["objdump", "-dw", "--no-show-raw-insn", path], text=True
)
counts = Counter()
sites = []
section = None
for line in dump.splitlines():
    if line.startswith("Disassembly of section "):
        section = line.split()[-1].rstrip(":")
        window.clear()
    if re.match(r"^[0-9a-f]+ <.*>:$", line):
        window.clear()
    parsed = re.fullmatch(r"\s*([0-9a-f]+):\s+(.+)", line)
    if not parsed:
        continue
    address, insn = parsed.groups()
    insn = insn.strip()
    counts[section] += 1
    if insn == "syscall":
        number = re.fullmatch(
            r"mov\s+\$(0x[0-9a-f]+),%eax", window[-1][1] if window else ""
        )
        if not number:
            sys.exit(f"unknown syscall number at {address}")
        nr = int(number[1], 16)
        sites.append(("0x" + address, nr))
        if nr == 2:
            if len(window) != 4:
                sys.exit(f"incomplete open arguments at {address}")
            flags = re.fullmatch(r"mov\s+\$(0x[0-9a-f]+),%esi", window[1][1])
            mode = re.fullmatch(r"mov\s+\$(0x[0-9a-f]+),%edx", window[2][1])
            if not flags or not mode:
                sys.exit(f"unknown open flags or mode at {address}")
            name = pathname(window[0][1], window[1][0], base, rodata)
            open_sites.append((address, (int(flags[1], 16), int(mode[1], 16), name)))
    window.append((int(address, 16), insn))
observed = Counter(n for _, n in sites)
if observed != EXPECTED:
    sys.exit(
        f"unexpected syscall counts: extra {observed - EXPECTED}, missing {EXPECTED - observed}"
    )
if Counter(rule for _, rule in open_sites) != Counter(OPEN_RULES.keys()):
    sys.exit(f"unexpected open path/flags/mode: {open_sites}")
print(
    f"ELF size {path.stat().st_size:,} bytes. GNU objdump counts {sum(counts.values()):,} disassembled instructions across executable sections, including alignment instructions."
)
print()
print("| Section | Instructions |\n|---|---:|")
for section, count in counts.items():
    print(f"| `{section}` | {count:,} |")
print()
print("| Syscall instruction VA | Number | Linux x86-64 call |\n|---|---:|---|")
for address, number in sites:
    print(f"| `{address}` | {number} | `{CALLS[number]}` |")

print(
    "\n| open instruction VA | Flags | Mode argument | Path in .rodata | Use |\n|---|---:|---:|---|---|"
)
for address, (flags, mode, name) in open_sites:
    print(
        f"| `0x{address}` | `0x{flags:x}` | `0o{mode:o}` | `{name.decode()}` | {OPEN_RULES[flags, mode, name]} |"
    )
