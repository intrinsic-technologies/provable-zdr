#!/usr/bin/env python3
"""Parse the raw newc headers independently of the writer, including rdev and root metadata."""
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

REPO = Path(__file__).resolve().parents[1]
TOOL = REPO/'image/mkcpio.py'


def parse(archive):
    entries = {}
    p = 0
    while p < len(archive):
        assert archive[p:p+6] == b'070701'
        fields = [int(archive[i:i+8], 16) for i in range(p+6,p+110,8)]
        _, mode, uid, gid, _, mtime, size, _, _, major, minor, length, _ = fields
        p += 110
        name = archive[p:p+length-1].decode()
        p = (p+length+3)&~3
        body = archive[p:p+size]
        p = (p+size+3)&~3
        if name == 'TRAILER!!!':
            assert p == len(archive)
            return entries
        assert name not in entries and (uid, gid, mtime) == (0,0,0)
        entries[name] = (mode,major,minor,body)
    raise AssertionError('missing trailer')


class GateArchive(unittest.TestCase):
    def test_exact_root_and_reproducibility(self):
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp)/'initramfs.cpio'
            src = Path(tmp)/'input'
            src.write_bytes(b'test')
            cmd = [sys.executable,'-I',TOOL,'gate','--out',out,'--nsm-minor','259']
            for path in ('init','engine','t'):
                cmd.extend(['--file',f'/{path}={src}'])
            subprocess.run(cmd,check=True)
            first = out.read_bytes()
            subprocess.run(cmd,check=True)
            self.assertEqual(first,out.read_bytes())
            entries = parse(first)
            subprocess.run([sys.executable,'-I',TOOL,'marker','--out',out],check=True)
            entries.update(parse(out.read_bytes()))
            self.assertEqual(entries,{
                '.':(0o40755,0,0,b''), 'dev':(0o40755,0,0,b''),
                'init':(0o100555,0,0,b'test'), 'engine':(0o100555,0,0,b'test'),
                't':(0o100444,0,0,b'test'), 'dev/nsm':(0o20600,10,259,b''),
                '.zdr-eif':(0o100444,0,0,b'ZDR-EIF-MARKER\n\0'),
            })


if __name__=='__main__':
    unittest.main()
