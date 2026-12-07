"""Drive a single guest over the relay's wire socket and check every response byte."""
import os
import select
import socket
import struct
import subprocess
import sys

from zdrlib import Tag, dec

CASES = ('malformed', 'partial', 'chunk-tag', 'close-weights', 'req-counter', 'req-tag', 'end-tag')
READY_CASES = CASES[4:]


def flipped(body):
    return body[:-1] + bytes([body[-1] ^ 1])


def silence(sock, seconds, eof=False):
    if select.select([sock], [], [], seconds)[0]:
        data = sock.recv(1)
        if data or not eof:
            raise AssertionError(f'unexpected gate response {data.hex() or "EOF"}')


def guest_case(sock, case, fixture, slot_ms):
    from gate_wire import END, REQ, nonce, recv, send, setup

    # A genuine DOC proves the VM is processing input before any silence assertion.
    challenge = os.urandom(32)
    send(sock, 1, challenge)
    doc = dec(recv(sock, 0x81))
    payload = dec((doc.value if isinstance(doc, Tag) else doc)[2])
    assert payload['nonce'] == challenge
    quiet = (slot_ms + 200) / 1000 + 1
    if case == 'malformed':
        sock.sendall(b'BAD' + bytes([4]) + struct.pack('>I', 97) + bytes(97))
        send(sock, 1, challenge)  # a gate still serving would send FAIL
        silence(sock, quiet)
        return
    if case == 'partial':
        sock.sendall(b'ZG1\x04' + struct.pack('>I', 97) + bytes(48))
        sock.shutdown(socket.SHUT_WR)
        silence(sock, quiet, eof=True)
        return

    load, weights, req, rep = setup(payload['public_key'])
    send(sock, 4, load)
    with subprocess.Popen([sys.executable, '-I', fixture], stdout=subprocess.PIPE) as source:
        try:
            for j in range(6829):
                size = 672000 if j == 6828 else 1048576
                chunk = source.stdout.read(size)
                assert len(chunk) == size
                body = weights.encrypt(nonce(j), chunk, b'zdr-w/v1')
                if case == 'chunk-tag' and j == 1:
                    send(sock, 3, flipped(body))
                    assert recv(sock, 0x84) == b''
                    send(sock, 1, challenge)
                    silence(sock, quiet)
                    return
                send(sock, 3, body)
                if j == 0 and case in ('close-weights', 'chunk-tag'):
                    # Two out-of-order frames prove the first chunk was processed
                    # and distinguish a serving guest from an earlier terminal FAIL.
                    for _ in range(2):
                        send(sock, 1, challenge)
                        assert recv(sock, 0x84) == b''
                if case == 'close-weights' and j == 0:
                    # Deliver EOF to PID 1, keeping the read half for any leaked reply.
                    sock.shutdown(socket.SHUT_WR)
                    silence(sock, quiet, eof=True)
                    return
            assert source.stdout.read(1) == b'' and source.wait() == 0
        finally:
            if source.poll() is None:
                source.terminate()
            source.stdout.close()

    assert rep.decrypt(b'\xff'*12, recv(sock, 0x85), b'zdr-gate/v1 ready') == b'READY'
    good_end = bytes(8) + req.encrypt(nonce(0, 1), b'END', END)
    if case == 'end-tag':
        send(sock, 6, flipped(good_end))
    else:
        i = int(case == 'req-counter')
        body = i.to_bytes(8, 'big') + req.encrypt(nonce(i), bytes(1024), REQ)
        send(sock, 2, flipped(body) if case == 'req-tag' else body)
    assert recv(sock, 0x84) == b'', case
    silence(sock, quiet)
    # Rejection must leave counter zero available for an authenticated END.
    send(sock, 6, good_end)
    send(sock, 1, challenge)
    silence(sock, quiet)
