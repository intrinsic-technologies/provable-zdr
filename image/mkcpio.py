#!/usr/bin/env -S python3 -I
"""Deterministic newc cpio builder for the zdr initramfs and the inert EIF marker ramdisk.

    mkcpio.py initramfs --out FILE --file /init=SRC [--file DEST=SRC ...] [--listing JSON]
    mkcpio.py marker    --out FILE [--listing JSON]

Layout:
    /init                      zdr-init (static)
    /bin/zdr-net /bin/zdr-seal /bin/zdr-sess /bin/zdr-unwrap
    /engine                    the engine ELF (phase 1-2)
    /tokenizer.bin             llama2.c vocabulary
    /etc/zdr/image-manifest.cbor
The marker ramdisk holds only /.zdr-eif with the 16 bytes "ZDR-EIF-MARKER\\n\\0".

Determinism: entries sorted by path (every parent directory is emitted before its children),
inode numbers assigned in that order from 1, mtime 0, uid/gid 0, nlink 1 (2 for directories),
device numbers 0, modes only from MODE_TABLE below. Only the paths of §7 are accepted; the output
depends on nothing but the destination paths and the file bytes.
"""
import argparse
import hashlib
import json
import re
import sys

MARKER_PATH = '.zdr-eif'
MARKER_BYTES = b'ZDR-EIF-MARKER\n\x00'
assert len(MARKER_BYTES) == 16

S_IFDIR, S_IFREG = 0o040000, 0o100000

# (regex over the path without a leading '/', file type, permission bits)
MODE_TABLE = [
    (r'init', 'file', 0o500),
    (r'bin', 'dir', 0o555),
    (r'bin/zdr-(net|seal|sess|unwrap)', 'file', 0o555),
    (r'engine', 'file', 0o444),
    (r'tokenizer\.bin', 'file', 0o444),
    (r'etc', 'dir', 0o555),
    (r'etc/zdr', 'dir', 0o555),
    (r'etc/zdr/image-manifest\.cbor', 'file', 0o444),
]
MARKER_TABLE = [(re.escape(MARKER_PATH), 'file', 0o444)]
# Test images only (--test-paths; tests/ and the integration harness): extra data under
# /etc/zdr/test and extra executables under /etc/zdr/test/bin. A release build never passes it.
TEST_TABLE = [
    (r'etc/zdr/test', 'dir', 0o555),
    (r'etc/zdr/test/bin', 'dir', 0o555),
    (r'etc/zdr/test/bin/[a-z0-9][a-z0-9.-]*', 'file', 0o555),
    (r'etc/zdr/test/[a-z0-9][a-z0-9.-]*', 'file', 0o444),
]


def lookup(table, path, kind):
    for pat, k, perm in table:
        if re.fullmatch(pat, path):
            if k != kind:
                raise SystemExit(f'mkcpio: {path}: table says {k}, entry is {kind}')
            return perm
    raise SystemExit(f'mkcpio: {path}: not a path of the layout')


def header(ino, mode, nlink, size, namesize, major=0, minor=0):
    fields = [ino, mode, 0, 0, nlink, 0, size, 0, 0, major, minor, namesize, 0]
    return b'070701' + b''.join(b'%08X' % v for v in fields)


def pad4(n):
    return b'\x00' * ((4 - n % 4) % 4)


def build(entries, table, nsm_minor=None):
    """entries: dict path -> bytes (files). Parent directories are added automatically."""
    nodes = {}
    for path, data in entries.items():
        if path.startswith('/') or path.endswith('/') or '//' in path or path in ('', '.'):
            raise SystemExit(f'mkcpio: bad path {path!r}')
        parts = path.split('/')
        for i in range(1, len(parts)):
            d = '/'.join(parts[:i])
            if d in entries:
                raise SystemExit(f'mkcpio: {d} is both a file and a directory')
            nodes[d] = None
        nodes[path] = data
    if nsm_minor is not None:
        nodes.update({'.': None, 'dev': None, 'dev/nsm': b''})
    out = bytearray()
    listing = []
    for ino, path in enumerate(sorted(nodes), 1):
        data = nodes[path]
        name = path.encode() + b'\x00'
        major = minor = 0
        if path == 'dev/nsm' and nsm_minor is not None:
            major, minor = 10, nsm_minor
            mode, nlink, body = 0o020600, 1, b''
        elif data is None:
            perm = lookup(table, path, 'dir')
            mode, nlink, body = S_IFDIR | perm, 2, b''
        else:
            perm = lookup(table, path, 'file')
            mode, nlink, body = S_IFREG | perm, 1, data
        h = header(ino, mode, nlink, len(body), len(name), major, minor)
        out += h + name + pad4(len(h) + len(name)) + body + pad4(len(body))
        listing.append({'path': '/' if path == '.' else '/' + path, 'mode': '%06o' % mode, 'size': len(body),
                        'sha384': hashlib.sha384(body).hexdigest() if data is not None else None})
        if major:
            listing[-1].update({'major': major, 'minor': minor})
    name = b'TRAILER!!!\x00'
    h = header(0, 0, 1, 0, len(name))
    out += h + name + pad4(len(h) + len(name))
    return bytes(out), listing


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('layout', choices=['initramfs', 'gate', 'marker'])
    ap.add_argument('--nsm-minor', type=int)
    ap.add_argument('--out', required=True)
    ap.add_argument('--file', action='append', default=[], metavar='DEST=SRC')
    ap.add_argument('--listing')
    ap.add_argument('--test-paths', action='store_true', help='also accept /etc/zdr/test/... (test images only)')
    a = ap.parse_args()

    if a.layout == 'marker':
        if a.file:
            raise SystemExit('mkcpio: the marker ramdisk takes no --file')
        data, listing = build({MARKER_PATH: MARKER_BYTES}, MARKER_TABLE)
    else:
        entries = {}
        for spec in a.file:
            dest, sep, src = spec.partition('=')
            if not sep or not dest.startswith('/'):
                raise SystemExit(f'mkcpio: --file wants /DEST=SRC, got {spec!r}')
            dest = dest[1:]
            if dest in entries:
                raise SystemExit(f'mkcpio: duplicate {dest}')
            with open(src, 'rb') as f:
                entries[dest] = f.read()
        if 'init' not in entries:
            raise SystemExit('mkcpio: the initramfs needs /init')
        if a.layout == 'gate':
            if set(entries) != {'init', 'engine', 't'} or a.test_paths:
                ap.error('gate requires exactly /init, /engine and /t')
            if a.nsm_minor is None or not 0 <= a.nsm_minor < (1 << 20):
                ap.error('gate requires a measured Linux device minor')
            table = [(r'\.|dev', 'dir', 0o755), ('init|engine', 'file', 0o555), ('t', 'file', 0o444)]
            data, listing = build(entries, table, a.nsm_minor)
        else:
            data, listing = build(entries, MODE_TABLE + (TEST_TABLE if a.test_paths else []))

    with open(a.out, 'wb') as f:
        f.write(data)
    summary = {'layout': a.layout, 'out': a.out, 'size': len(data), 'test_paths': bool(a.test_paths),
               'sha256': hashlib.sha256(data).hexdigest(),
               'sha384': hashlib.sha384(data).hexdigest(), 'entries': listing}
    if a.listing:
        with open(a.listing, 'w', encoding='utf-8') as f:
            json.dump(summary, f, indent=1, sort_keys=True)
            f.write('\n')
    print(f"mkcpio: {a.out}: {len(listing)} entries, {len(data)} bytes, sha256 {summary['sha256']}",
          file=sys.stderr)


if __name__ == '__main__':
    main()
