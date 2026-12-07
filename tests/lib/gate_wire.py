"""ZG1 and gate HPKE helpers shared by native and QEMU protocol tests."""
import hmac
import os
import struct
from cryptography.hazmat.primitives.asymmetric import ec
from cryptography.hazmat.primitives.ciphers.aead import AESGCM
from cryptography.hazmat.primitives.serialization import Encoding, PublicFormat

SUITE = b"HPKE\x00\x10\x00\x01\x00\x01"
KEM = b"KEM\x00\x10"
REQ, REP, END = (b"zdr-gate/v1 " + s for s in (b"req", b"rep", b"end"))


def nonce(i, domain=0):
    return struct.pack(">IQ", domain, i)


def setup(pk):
    peer = ec.EllipticCurvePublicKey.from_encoded_point(ec.SECP256R1(), pk)
    ephemeral = ec.generate_private_key(ec.SECP256R1())
    enc = ephemeral.public_key().public_bytes(
        Encoding.X962, PublicFormat.UncompressedPoint
    )

    def extract(suite, salt, label, data):
        return hmac.digest(salt, b"HPKE-v1" + suite + label + data, "sha256")

    def expand(suite, key, label, info, size):
        return hmac.digest(
            key,
            struct.pack(">H", size) + b"HPKE-v1" + suite + label + info + b"\1",
            "sha256",
        )[:size]

    prk = extract(KEM, b"", b"eae_prk", ephemeral.exchange(ec.ECDH(), peer))
    shared = expand(KEM, prk, b"shared_secret", enc + pk, 32)
    ctx = (
        b"\0"
        + extract(SUITE, b"", b"psk_id_hash", b"")
        + extract(SUITE, b"", b"info_hash", b"zdr-gate/v1")
    )
    secret = extract(SUITE, shared, b"secret", b"")
    derive = lambda label, size: expand(SUITE, secret, label, ctx, size)
    exporter = derive(b"exp", 32)
    key = os.urandom(16)
    load = enc + AESGCM(derive(b"key", 16)).encrypt(derive(b"base_nonce", 12), key, b"")
    return (
        load,
        AESGCM(key),
        *(AESGCM(expand(SUITE, exporter, b"sec", label, 16)) for label in (REQ, REP)),
    )


def exact(s, n):
    data = bytearray()
    while len(data) < n:
        part = s.recv(n - len(data))
        assert part, "unexpected EOF"
        data.extend(part)
    return bytes(data)


def send(s, k, b):
    s.sendall(struct.pack(">3sBI", b"ZG1", k, len(b)) + b)


def recv(s, k):
    magic, t, n = struct.unpack(">3sBI", exact(s, 8))
    assert (magic, t) == (b"ZG1", k), (magic, t, k)
    return exact(s, n)
