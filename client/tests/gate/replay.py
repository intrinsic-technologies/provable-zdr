#!/usr/bin/env python3
"""Exercise ZR3 replay outcomes using the native runq stand-in."""
from pathlib import Path
import struct
import subprocess as sp
import sys
import tempfile


def check(client, root, line, ending, output, success=True, *, cutoff=None, truncated=False):
    (root/'user').write_bytes(line)
    frame = struct.pack('>3scBI', b'ZR3', ending, truncated, len(output)) + output
    (root/'frame').write_bytes(frame.ljust(13857, b'\0'))
    args = [client, 'replay']
    if cutoff is not None:
        args += ['--cutoff-ms', str(cutoff)]
    # An N frame is refused before any launch, so its engine path need not exist.
    engine = root/('missing' if ending == b'N' else 'engine')
    result = sp.run([*args, engine, root/'model', root/'t', root/'sys', root/'user', root/'frame'],
                    timeout=10, capture_output=True)
    assert (result.returncode == 0) == success, (line, ending, len(output), result.stderr)
    return result


def main():
    client = Path(sys.argv[1]).resolve()
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        sp.run(['cc', '-O2', Path(__file__).with_name('echo.c'), '-o', root/'engine'], check=True)
        (root/'model').write_bytes(b'Z')
        (root/'sys').write_bytes(b'A\0\n')
        prefix = b'A  \n'
        check(client, root, b'ok', b'0', prefix + b'ok\n')
        for line, ending in [(b'exit1', b'1'), (b'other', b'E'), (b'signal', b'S')]:
            check(client, root, line, ending, prefix)
        check(client, root, b'ok', b'0', prefix, False)
        check(client, root, b'exit1', b'E', prefix, False)
        check(client, root, b'ok', b'K', prefix)
        check(client, root, b'wait', b'K', prefix)
        check(client, root, b'ok', b'K', b'')
        check(client, root, b'ok', b'K', b'foreign', False)
        check(client, root, b'ok', b'K', prefix + b'ok\n!', False)
        # The engine never started in the enclave, so there is no run to replay.
        refused = check(client, root, b'ok', b'N', b'', False)
        assert b'FRAME has ending N' in refused.stderr and not refused.stdout, refused
        malformed = check(client, root, b'ok', b'N', b'X', False)
        assert b'invalid ZR3' in malformed.stderr, malformed
        check(client, root, b'ok', b'K', prefix, cutoff=200)
        check(client, root, b'wait', b'K', prefix + b'?', False, cutoff=200)
        # The guest loader can die before runq starts, even if local runq prints.
        check(client, root, b'ok', b'S', b'')
        (root/'sys').write_bytes(b'silent')
        check(client, root, b'ok', b'S', b'')
        check(client, root, b'ok', b'S', b'x', False)
        (root/'sys').write_bytes(b'long')
        for ending in (b'0', b'K'):
            check(client, root, b'ok', ending, b'x' * 13848, truncated=True)
            check(client, root, b'ok', ending, b'y' * 13848, False, truncated=True)
    print('Ending-aware replay passed for 0, 1, E, S and K; N frames are refused')


if __name__ == '__main__':
    main()
