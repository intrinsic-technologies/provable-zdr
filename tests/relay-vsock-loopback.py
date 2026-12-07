#!/usr/bin/env python3
"""Check `zdr-relay gate --cid` the way a Nitro parent runs it, over the host's vsock loopback.

usage: tests/relay-vsock-loopback.py RELAY STORE_DIR

Needs the vsock_loopback module (peer CID 1). A socket bound to CID 1 port 9000 stands in for
`nitro-cli run-enclave`, which binds port 9000 for the gate's boot heartbeat before it starts the
enclave. The relay must start beside it, bind port 5000 before printing its listening line, accept
a connection from CID 1 on port 5000 at once, and relay one ATTEST/DOC exchange.
Exit status 0 on success, 1 on failure, 77 when vsock loopback is unavailable.
"""
import http.client
import os
import socket
import subprocess as sp
import sys

LOCAL = 1


def exact(s, n):
    b = b''
    while len(b) < n:
        c = s.recv(n - len(b))
        if not c:
            raise EOFError('gate socket closed')
        b += c
    return b


def main():
    relay, store = sys.argv[1:3]
    try:
        heartbeat = socket.socket(socket.AF_VSOCK, socket.SOCK_STREAM)
        heartbeat.bind((LOCAL, 9000))
        heartbeat.listen(1)
    except OSError as e:
        print(f'skipped: no vsock loopback ({e})')
        return 77
    p = sp.Popen([relay, 'gate', '127.0.0.1:0', store, '--cid', str(LOCAL), 'true'],
                 stdout=sp.PIPE, stderr=sp.PIPE, text=True)
    try:
        line = p.stdout.readline().strip()
        if not line.startswith('zdr-relay listening on '):
            print(f'FAIL: relay did not start beside port 9000: {line!r} {p.stderr.read().strip()!r}')
            return 1
        gate = socket.socket(socket.AF_VSOCK, socket.SOCK_STREAM)
        gate.settimeout(10)
        try:
            gate.connect((LOCAL, 5000))  # no wait: the relay bound 5000 before printing
        except OSError as e:
            p.kill()
            print(f'FAIL: session connect: {e}; relay stderr: {p.stderr.read().strip()!r}')
            return 1
        nonce = os.urandom(32)
        conn = http.client.HTTPConnection('127.0.0.1', int(line.rsplit(':', 1)[1]), timeout=30)
        conn.request('POST', '/v3/session', body=nonce, headers={'Content-Length': '32'})
        head = exact(gate, 8)
        if head != b'ZG1\x01' + (32).to_bytes(4, 'big') or exact(gate, 32) != nonce:
            print(f'FAIL: unexpected ATTEST frame {head!r}')
            return 1
        doc = b'doc-' + os.urandom(28)
        gate.sendall(b'ZG1\x81' + len(doc).to_bytes(4, 'big') + doc)
        r = conn.getresponse()
        body = r.read()
        if r.status != 200 or body != doc:
            print(f'FAIL: HTTP {r.status}, DOC relayed: {body == doc}')
            return 1
        print('ok: relay ran beside port 9000, accepted CID 1 on port 5000 and relayed ATTEST/DOC')
        return 0
    finally:
        p.kill()
        p.wait(timeout=10)
        heartbeat.close()


if __name__ == '__main__':
    sys.exit(main())
