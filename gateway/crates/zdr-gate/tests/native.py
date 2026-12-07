#!/usr/bin/env python3
"""Run the native session cases against a test-hooks ELF on Linux x86-64."""

import contextlib
import os
from pathlib import Path
import re
import select
import socket
import struct
import subprocess
import sys
import tempfile
import time

sys.path.insert(0, str(Path(__file__).resolve().parents[4] / "tests/lib"))
from gate_wire import END, REP, REQ, exact, nonce, recv, send, setup

GATE = Path(sys.argv[1]).resolve()
DEADLINE_FAULTS = ("seconds-overflow", "timer-saturation", "reply-overflow")
HEADER = b"Z" * 256
WEIGHTS = HEADER + bytes(range(256)) * 2


def elf_symbols():
    result = {}
    for line in subprocess.check_output(["nm", GATE], text=True).splitlines():
        row = line.split()
        if len(row) == 3:
            result[row[2]] = int(row[0], 16)
    return result


SYMBOLS = elf_symbols()
IMAGE_RANGES = [
    ("p256_bss_start", "gate_p256_scratch_end"),
    ("hkdf_bss_start", "hkdf_bss_end"),
    ("aes_bss_start", "aes_bss_end"),
]
RECORD_STACK = ("gate_stack", "gate_top")
GATE_BSS = ("gate_bss_start", "gate_bss_end")


def read_region(p, bounds):
    start, end = map(SYMBOLS.__getitem__, bounds)
    with open(f"/proc/{p.pid}/mem", "rb", buffering=0) as mem:
        mem.seek(start)
        data = mem.read(end - start)
        assert len(data) == end - start
        return data


def scrubbed(p, ranges):
    for region in ranges:
        assert not any(read_region(p, region)), region


def seed_unused_workspace(p):
    # Only the last reserved byte of each workspace. No wrapper uses these
    # bytes after READY. This distinguishes erasure from boot-time zero-fill.
    with open(f"/proc/{p.pid}/mem", "r+b", buffering=0) as mem:
        for _, end in IMAGE_RANGES:
            mem.seek(SYMBOLS[end] - 1)
            assert mem.write(b"X") == 1


def paused(p, session):
    deadline = time.monotonic() + 6
    while time.monotonic() < deadline:
        assert p.poll() is None, p.returncode
        if Path(f"/proc/{p.pid}/wchan").read_text() in (
            "__do_sys_pause",
            "do_sys_pause",
        ):
            scrubbed(p, [GATE_BSS, *IMAGE_RANGES])
            if session.fileno() >= 0:
                assert not select.select([session], [], [], 0)[0], (
                    "unexpected terminal output"
                )
            return
        time.sleep(0.01)
    raise AssertionError("gate did not reach pause")


@contextlib.contextmanager
def session(root, model, engine, fault):
    pairs = [socket.socketpair() for _ in range(3)]
    front, back = zip(*pairs)
    for s in front:
        s.settimeout(15)
    beat, s, nsm = front
    fds = [x.fileno() for x in back]
    tracer = []
    if fault == "wait-error" or fault in DEADLINE_FAULTS:
        # -D keeps the gate a direct child for the /proc erasure checks.
        tracer = [
            "strace",
            "-D",
            "-qq",
            "-e",
            "trace=clock_gettime,fork,kill,wait4,clock_nanosleep",
            "-o",
            root / f"{fault}.trace",
        ]
    proc = subprocess.Popen(
        [
            *tracer,
            GATE,
            "ZDR_GATE_NATIVE_HOOK",
            *map(str, fds),
            engine,
            model,
            str(os.getuid()),
            str(os.getgid()),
            *([fault] if fault else []),
        ],
        pass_fds=fds,
        # Like enclave PID 1, observe EPIPE and perform terminal cleanup.
        restore_signals=False,
    )
    try:
        for x in back:
            x.close()
        assert exact(beat, 1) == b"\xb7"
        beat.sendall(b"\xb7")
        yield proc, s, nsm
    finally:
        proc.kill()
        proc.wait()
        for x in front:
            x.close()


def attest(s, nsm, invalid=False):
    challenge = os.urandom(32)
    send(s, 1, challenge)
    prefix = (
        b"\xa1kAttestation\xa3iuser_data\xf6enonce\x58\x20"
        + challenge
        + b"jpublic_key\x58\x41"
    )
    assert exact(nsm, len(prefix)) == prefix
    pk = exact(nsm, 65)
    doc = os.urandom(64)
    cbor = b"\xa1kAttestation\xa1hdocument\x58\x40" + doc
    if invalid:
        cbor += b"trailing"
    nsm.sendall(struct.pack(">I", len(cbor)) + cbor)
    if invalid:
        return
    assert recv(s, 0x81) == doc
    return setup(pk)


def run(root, case):
    model = root / ("model-" + case)
    engine = root / (
        "missing" if case in ("missing-engine", "status-write") else "engine"
    )
    fault = (
        case
        if case
        in (
            "pipe",
            "lines",
            "fork",
            "parent-error",
            "wait-error",
            "clock-error",
            *DEADLINE_FAULTS,
            "truncate-retry",
            "status-write",
            "cut-ready",
            "cut-rep",
            "short-ready",
        )
        else None
    )
    with session(root, model, engine, fault) as (p, s, nsm):
        baseline_fds = {x.name for x in Path(f"/proc/{p.pid}/fd").iterdir()}
        # The gate may still be closing its heartbeat descriptor.
        deadline = time.monotonic() + 5
        while len(baseline_fds) > 5:
            assert p.poll() is None and time.monotonic() < deadline
            time.sleep(0.005)
            baseline_fds = {x.name for x in Path(f"/proc/{p.pid}/fd").iterdir()}

        def terminal():
            paused(p, s)
            assert {x.name for x in Path(f"/proc/{p.pid}/fd").iterdir()} == baseline_fds
            assert not Path(f"/proc/{p.pid}/task/{p.pid}/children").read_text().strip()
            if model.exists():
                assert model.stat().st_size == 0

        def close_after_header(kind, n):
            assert exact(s, 8) == struct.pack(">3sBI", b"ZG1", kind, n)
            s.close()
            nsm.sendall(b"!")
            terminal()

        if case in ("magic", "length", "unknown", "eof"):
            if case == "eof":
                s.shutdown(socket.SHUT_WR)
            else:
                s.sendall(
                    {
                        "magic": b"BAD\1" + bytes(3) + b" ",
                        "length": b"ZG1\1" + bytes(4),
                        "unknown": b"ZG1\x77" + bytes(4),
                    }[case]
                )
            terminal()
            return
        send(s, 4, bytes(97))
        assert recv(s, 0x84) == b""
        if case == "bad-nsm":
            attest(s, nsm, invalid=True)
            terminal()
            return
        load, kw, req, rep = attest(s, nsm)
        if case == "bad-point":
            load = b"\x04" + bytes(64) + load[65:]
        if case == "bad-load":
            load = load[:-1] + bytes([load[-1] ^ 1])
        send(s, 4, load)
        if case in ("bad-load", "bad-point"):
            assert recv(s, 0x84) == b""
            terminal()
            return
        for j, chunk in enumerate([WEIGHTS[:512], WEIGHTS[512:]]):
            if case == "bad-header" and j == 0:
                chunk = bytes(512)
            ct = kw.encrypt(nonce(j), chunk, b"zdr-w/v1")
            if case == "bad-chunk" and j == 1:
                ct = ct[:-1] + bytes([ct[-1] ^ 1])
            send(s, 3, ct)
            if (case == "bad-header" and j == 0) or (case == "bad-chunk" and j == 1):
                assert recv(s, 0x84) == b""
                terminal()
                return
        if case == "cut-ready":
            close_after_header(0x85, 21)
            return
        if case == "short-ready":
            assert exact(s, 8) == b"ZG1\x85" + struct.pack(">I", 21)
            terminal()
            return
        assert (
            rep.decrypt(bytes([255]) * 12, recv(s, 0x85), b"zdr-gate/v1 ready")
            == b"READY"
        )
        assert model.read_bytes() == WEIGHTS
        scrubbed(p, [RECORD_STACK, *IMAGE_RANGES])
        if case == "terminal-wipe":
            seed_unused_workspace(p)
            s.sendall(b"badmagic")
            terminal()
            return

        def request(i, mode):
            data = struct.pack(">H510sH510s", 3, b"A\0\n", len(mode), mode)
            send(s, 2, i.to_bytes(8, "big") + req.encrypt(nonce(i), data, REQ))

        if case == "cut-rep":
            request(0, b"ok")
            close_after_header(0x82, 13881)
            return
        if case in ("parent-error", "wait-error", "clock-error", *DEADLINE_FAULTS):
            request(0, b"late")
            terminal()
            if case in DEADLINE_FAULTS:
                calls = (root / f"{case}.trace").read_text().splitlines()
                assert len(calls) == 1 and calls[0].startswith(
                    "clock_gettime(CLOCK_MONOTONIC,"
                ), calls
            if case == "wait-error":
                calls = (root / "wait-error.trace").read_text().splitlines()
                [kill, wait] = [
                    line for line in calls if line.startswith(("kill(", "wait4("))
                ]
                pid = re.fullmatch(r"kill\((\d+), SIGKILL\)\s+= 0", kill)[1]
                assert re.fullmatch(rf"wait4\({pid}, .*\)\s+= {pid}", wait), wait
            return
        if case == "truncate-retry":
            start = time.monotonic()
            send(s, 6, bytes(8) + req.encrypt(nonce(0, 1), b"END", END))
            syscall = Path(f"/proc/{p.pid}/syscall")
            while syscall.read_text().split()[:3] != ["230", "0x1", "0x0"]:
                assert time.monotonic() - start < 3, "missing relative truncation sleep"
                time.sleep(0.005)
            assert model.read_bytes() == WEIGHTS
            assert not select.select([s], [], [], 0)[0]
            terminal()
            assert time.monotonic() - start >= 1
            return
        if case in ("missing-engine", "pipe", "lines", "fork", "status-write"):
            t = time.monotonic()
            request(0, b"ok")
            ending = b"K" if case == "status-write" else b"N"
            expected = b"ZR3" + ending + bytes(13853)
            if case == "fork":
                # Fork failed: the only nanosleep for this request is the
                # final release sleep. Inspect the precomputed wire bytes.
                stop = time.monotonic() + 1.3
                while not Path(f"/proc/{p.pid}/syscall").read_text().startswith("230 "):
                    assert time.monotonic() < stop
                    time.sleep(0.005)
                scrubbed(p, [RECORD_STACK, *IMAGE_RANGES])
                wire = (
                    b"ZG1\x82"
                    + struct.pack(">I", 13881)
                    + bytes(8)
                    + rep.encrypt(nonce(0), expected, REP)
                )
                assert wire in read_region(p, GATE_BSS)
                assert {
                    x.name for x in Path(f"/proc/{p.pid}/fd").iterdir()
                } == baseline_fds
            body = recv(s, 0x82)
            assert body[:8] == bytes(8)
            assert rep.decrypt(nonce(0), body[8:], REP) == expected
            assert time.monotonic() - t >= 1.54
            send(s, 6, (1).to_bytes(8, "big") + req.encrypt(nonce(1, 1), b"END", END))
            terminal()
            return
        send(s, 2, bytes(1048))
        assert recv(s, 0x84) == b""
        send(s, 6, bytes(27))
        assert recv(s, 0x84) == b""
        for i, (mode, ending, out) in enumerate(
            [
                (b"ok", b"0", b"A  \nok\n"),
                (b"error", b"1", b""),
                (b"other", b"E", b""),
                (b"crash", b"S", b""),
                (b"late", b"K", b""),
                (b"long", b"0", b"x" * 13848),
            ]
        ):
            if i in (0, 1):
                request(1 - i, b"ok")
                assert recv(s, 0x84) == b""
            t = time.monotonic()
            request(i, mode)
            ct = recv(s, 0x82)
            assert time.monotonic() - t >= 1.54
            assert len(ct) == 13881 and ct[:8] == i.to_bytes(8, "big")
            pt = rep.decrypt(nonce(i), ct[8:], REP)
            assert pt == b"ZR3" + ending + bytes([mode == b"long"]) + struct.pack(
                ">I", len(out)
            ) + out.ljust(13848, b"\0"), (mode, pt[:16])
        seed_unused_workspace(p)
        send(
            s, 6, (i + 1).to_bytes(8, "big") + req.encrypt(nonce(i + 1, 1), b"END", END)
        )
        terminal()


with tempfile.TemporaryDirectory(dir=GATE.parent) as tmp:
    root = Path(tmp)
    subprocess.run(
        ["cc", "-O2", Path(__file__).with_name("fake-engine.c"), "-o", root / "engine"],
        check=True,
    )
    for case in (
        "magic",
        "unknown",
        "length",
        "eof",
        "bad-nsm",
        "bad-point",
        "bad-load",
        "bad-chunk",
        "bad-header",
        "missing-engine",
        "terminal-wipe",
        "pipe",
        "lines",
        "fork",
        "parent-error",
        "wait-error",
        "clock-error",
        *DEADLINE_FAULTS,
        "truncate-retry",
        "status-write",
        "cut-ready",
        "short-ready",
        "cut-rep",
        "session",
    ):
        run(root, case)
        print(case, "PASS", flush=True)
