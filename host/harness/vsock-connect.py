#!/usr/bin/env -S python3 -I
"""Connect a host process to an enclave vsock port through vhost-device-vsock's unix socket.

    vsock-connect.py --uds RUN/vsock.sock --port 5000 [--send FILE] [--out FILE] [--timeout S]

This is how a host tool (e.g. zdr-relay under QEMU) reaches the enclave's port 5000: connect to the
backend's uds-path socket, write "CONNECT <port>\\n", read the "OK <host_port>\\n" line, and from then
on the stream is the enclave connection. (On Nitro the same tool would connect AF_VSOCK to
CID <enclave-cid>, port 5000.) Sends FILE if given, half-closes, reads until EOF, writes the bytes
to --out (or stdout).
"""
import argparse
import socket
import sys


def connect(uds, port, timeout):
    s = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
    s.settimeout(timeout)
    s.connect(uds)
    s.sendall(b'CONNECT %d\n' % port)
    line = b''
    while not line.endswith(b'\n'):
        c = s.recv(1)
        if not c:
            raise SystemExit(f'vsock-connect: backend closed during handshake (got {line!r})')
        line += c
    if not line.startswith(b'OK '):
        raise SystemExit(f'vsock-connect: handshake failed: {line!r}')
    return s


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--uds', required=True)
    ap.add_argument('--port', type=int, required=True)
    ap.add_argument('--send')
    ap.add_argument('--out')
    ap.add_argument('--timeout', type=float, default=10)
    a = ap.parse_args()
    s = connect(a.uds, a.port, a.timeout)
    if a.send:
        with open(a.send, 'rb') as f:
            s.sendall(f.read())
        s.shutdown(socket.SHUT_WR)
    data = bytearray()
    while True:
        try:
            b = s.recv(65536)
        except socket.timeout:
            break
        if not b:
            break
        data += b
    s.close()
    if a.out:
        with open(a.out, 'wb') as f:
            f.write(data)
    else:
        sys.stdout.buffer.write(data)
    print(f'vsock-connect: port {a.port}: {len(data)} bytes', file=sys.stderr)


if __name__ == '__main__':
    main()
