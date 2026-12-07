"""CBOR encoder and decoder for the gate tests. Standard library only."""
import struct


# ------------------------------------------------------------------------------------------ CBOR

class Tag:
    def __init__(self, tag, value):
        self.tag, self.value = tag, value

    def __repr__(self):
        return f'Tag({self.tag}, {self.value!r})'


def _head(major, n):
    if n < 24:
        return bytes([major << 5 | n])
    for ai, fmt in ((24, '>B'), (25, '>H'), (26, '>I'), (27, '>Q')):
        if n < 1 << (8 * struct.calcsize(fmt)):
            return bytes([major << 5 | ai]) + struct.pack(fmt, n)
    raise ValueError(n)


def enc(v):
    """Canonical CBOR (RFC 8949 §4.2.1): shortest heads, definite lengths, map keys sorted bytewise."""
    if v is None:
        return b'\xf6'
    if isinstance(v, bool):
        return b'\xf5' if v else b'\xf4'
    if isinstance(v, int):
        return _head(0, v) if v >= 0 else _head(1, -1 - v)
    if isinstance(v, (bytes, bytearray)):
        return _head(2, len(v)) + bytes(v)
    if isinstance(v, str):
        b = v.encode('utf-8')
        return _head(3, len(b)) + b
    if isinstance(v, (list, tuple)):
        return _head(4, len(v)) + b''.join(enc(x) for x in v)
    if isinstance(v, dict):
        items = sorted(((enc(k), enc(x)) for k, x in v.items()), key=lambda kv: kv[0])
        return _head(5, len(items)) + b''.join(k + x for k, x in items)
    if isinstance(v, Tag):
        return _head(6, v.tag) + enc(v.value)
    raise TypeError(type(v))


class _Dec:
    def __init__(self, b):
        self.b, self.p = b, 0

    def take(self, n):
        if self.p + n > len(self.b):
            raise ValueError('CBOR: truncated')
        s = self.b[self.p:self.p + n]
        self.p += n
        return s

    def item(self, depth=0):
        if depth > 32:
            raise ValueError('CBOR: too deep')
        ib = self.take(1)[0]
        major, ai = ib >> 5, ib & 31
        if major == 7:
            return {20: False, 21: True, 22: None}[ai]
        if ai < 24:
            n = ai
        elif ai <= 27:
            n = int.from_bytes(self.take(1 << (ai - 24)), 'big')
        else:
            raise ValueError('CBOR: indefinite or reserved length')
        if major == 0:
            return n
        if major == 1:
            return -1 - n
        if major == 2:
            return bytes(self.take(n))
        if major == 3:
            return self.take(n).decode('utf-8')
        if major == 4:
            return [self.item(depth + 1) for _ in range(n)]
        if major == 5:
            d = {}
            for _ in range(n):
                k = self.item(depth + 1)
                d[k] = self.item(depth + 1)
            return d
        return Tag(n, self.item(depth + 1))


def dec(b):
    d = _Dec(b)
    v = d.item()
    if d.p != len(b):
        raise ValueError('CBOR: trailing bytes')
    return v


def jsonable(v):
    if isinstance(v, (bytes, bytearray)):
        return bytes(v).hex()
    if isinstance(v, dict):
        return {str(k): jsonable(x) for k, x in v.items()}
    if isinstance(v, list):
        return [jsonable(x) for x in v]
    if isinstance(v, Tag):
        return {'tag': v.tag, 'value': jsonable(v.value)}
    return v
