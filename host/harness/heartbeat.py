#!/usr/bin/env -S python3 -I
"""Nitro boot-heartbeat responder for the local QEMU harness (the role nitro-cli plays on a parent).

    heartbeat.py --listen RUN/vsock.sock_9000 [--log RUN/heartbeat.jsonl]

vhost-device-vsock (unix-socket backend, patched so the host side is CID 3) turns the enclave's
connect(CID 3, port 9000) into a connection to the unix socket `<uds-path>_9000`. For each
connection this reads one byte, answers 0xB7 if the byte was 0xB7, closes, and appends one JSON
line to the log.
"""
import argparse
import json
import os
import socket
import time


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--listen', required=True)
    ap.add_argument('--log')
    a = ap.parse_args()
    try:
        os.unlink(a.listen)
    except FileNotFoundError:
        pass
    srv = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
    srv.bind(a.listen)
    srv.listen(4)
    while True:
        conn, _ = srv.accept()
        t = time.time()
        conn.settimeout(10)
        rec = {'time': t, 'event': 'connection'}
        try:
            b = conn.recv(1)
            rec['got'] = b.hex()
            if b == b'\xb7':
                conn.sendall(b'\xb7')
                rec['replied'] = 'b7'
            else:
                rec['replied'] = None
        except OSError as e:
            rec['error'] = str(e)
        finally:
            conn.close()
        if a.log:
            with open(a.log, 'a', encoding='utf-8') as f:
                f.write(json.dumps(rec, sort_keys=True) + '\n')


if __name__ == '__main__':
    main()
