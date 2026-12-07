#!/usr/bin/env python3
"""Stream a deterministic release-shaped fixture to stdout, or make a sparse replay copy.

The embeddings and final RMS weight are one. All layers are zero. Classifier
row 3 wins greedy sampling (token <0x00>), so output stabilizes after the prompt.
"""
import argparse
import struct
import sys

SIZE = 7_160_348_928
CHUNK = 1 << 20
DIM, VOCAB, GROUP = 4096, 32000, 64
HEADER = struct.pack('<9IBI', 0x616b3432, 2, DIM, 11008, 32, 32, 32, VOCAB, 4096, 0, GROUP).ljust(256, b'\0')


def generate(out, sparse):
    one = struct.pack('<f', 1)
    embeddings = DIM * VOCAB
    rms_len = (32 * 2 + 1) * DIM * 4
    classifier = SIZE - embeddings - embeddings // GROUP * 4
    intervals = [
        (0, HEADER, len(HEADER)),
        (256, one, rms_len),
        (256 + rms_len, b'\1', embeddings),
        (256 + rms_len + embeddings, one, embeddings // GROUP * 4),
        (classifier + 3 * DIM, b'\1', DIM),
        (classifier + embeddings + 3 * DIM // GROUP * 4, one, DIM // GROUP * 4),
    ]
    pos = 0

    def emit(pattern, count):
        block = pattern * (CHUNK // len(pattern))
        while count:
            n = min(len(block), count)
            out.write(block[:n])
            count -= n

    for start, pattern, count in intervals:
        if sparse:
            out.seek(start)
        else:
            emit(b'\0', start - pos)
        emit(pattern, count)
        pos = start + count
    if sparse:
        out.truncate(SIZE)
    else:
        emit(b'\0', SIZE - pos)


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--sparse', metavar='NEW_FILE')
    args = ap.parse_args()
    if args.sparse:
        with open(args.sparse, 'xb') as f:
            generate(f, True)
    else:
        generate(sys.stdout.buffer, False)
