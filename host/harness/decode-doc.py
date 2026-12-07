#!/usr/bin/env -S python3 -I
"""Decode an NSM attestation document (COSE_Sign1) into JSON, for evidence only. Verifies nothing.

    decode-doc.py DOC.cbor [--json OUT]

Byte strings are shown as lower-case hex; the payload map is decoded; PCR keys become strings.
"""
import argparse
import hashlib
import json
import struct
import sys


class Dec:
    def __init__(self, b):
        self.b, self.p = b, 0

    def take(self, n):
        if self.p + n > len(self.b):
            raise ValueError('truncated')
        s = self.b[self.p:self.p + n]
        self.p += n
        return s

    def arg(self, ai):
        if ai < 24:
            return ai
        if ai in (24, 25, 26, 27):
            n = 1 << (ai - 24)
            return int.from_bytes(self.take(n), 'big')
        raise ValueError(f'unsupported additional info {ai}')

    def item(self, depth=0):
        if depth > 16:
            raise ValueError('too deep')
        ib = self.take(1)[0]
        mt, ai = ib >> 5, ib & 31
        if mt == 7:
            simple = {20: False, 21: True, 22: None, 23: None}
            if ai in simple:
                return simple[ai]
            if ai == 27:
                return struct.unpack('>d', self.take(8))[0]
            raise ValueError(f'simple {ai}')
        n = self.arg(ai)
        if mt == 0:
            return n
        if mt == 1:
            return -1 - n
        if mt == 2:
            return bytes(self.take(n))
        if mt == 3:
            return self.take(n).decode('utf-8')
        if mt == 4:
            return [self.item(depth + 1) for _ in range(n)]
        if mt == 5:
            out = {}
            for _ in range(n):
                k = self.item(depth + 1)
                out[k] = self.item(depth + 1)
            return out
        if mt == 6:
            return {'__tag__': n, 'value': self.item(depth + 1)}


def loads(b):
    d = Dec(b)
    v = d.item()
    if d.p != len(b):
        raise ValueError(f'{len(b) - d.p} trailing bytes')
    return v


def jsonable(v):
    if isinstance(v, bytes):
        return v.hex()
    if isinstance(v, list):
        return [jsonable(x) for x in v]
    if isinstance(v, dict):
        return {str(k): jsonable(x) for k, x in v.items()}
    return v


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('doc')
    ap.add_argument('--json')
    a = ap.parse_args()
    raw = open(a.doc, 'rb').read()
    cose = loads(raw)
    tagged = isinstance(cose, dict) and cose.get('__tag__') == 18
    if tagged:
        cose = cose['value']
    prot, unprot, payload, sig = cose
    p = loads(payload)
    out = {
        'document_size': len(raw), 'document_sha384': hashlib.sha384(raw).hexdigest(),
        'cose_tag18': tagged, 'protected': jsonable(loads(prot)) if prot else {},
        'unprotected': jsonable(unprot), 'signature': sig.hex(),
        'signature_all_zero': all(x == 0 for x in sig),
        'payload_keys': sorted(p),
        'payload': jsonable(p),
        'pcr_indices_present': sorted(p.get('pcrs', {})),
    }
    s = json.dumps(out, indent=1, sort_keys=True) + '\n'
    if a.json:
        open(a.json, 'w').write(s)
    else:
        sys.stdout.write(s)


if __name__ == '__main__':
    main()
