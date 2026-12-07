#!/usr/bin/env -S python3 -I
"""zdr-pcr: compute the Nitro image PCRs (PCR0, PCR1, PCR2) of an EIF from its section bytes.

    zdr-pcr.py EIF [--json OUT] [--strict]

Written for provable-zdr from the EIF format definition, independently of
aws-nitro-enclaves-image-format's code (which image/zdr-pcr/aws-xcheck calls as a cross-check):

  * the file starts with a 548-byte big-endian header: magic ".eif", version u16, flags u16,
    default_mem u64, default_cpus u64, reserved u16, num_sections u16, section_offsets[32] u64,
    section_sizes[32] u64, unused u32, crc32 u32;
  * section i is at section_offsets[i]: a 12-byte header (type u16, flags u16, size u64), then data.
    Types: 1 kernel, 2 cmdline, 3 ramdisk, 4 signature, 5 metadata;
  * sections are measured in header index order; only section data is hashed, no headers or lengths;
  * PCRx = SHA-384(0^48 ‖ SHA-384(stream)) with
      PCR0 stream = kernel ‖ cmdline ‖ every ramdisk ‖ fold(flags)
      PCR1 stream = kernel ‖ cmdline ‖ first ramdisk
      PCR2 stream = every ramdisk after the first
    fold(flags) = the header flags with bit 0 (ARM64) cleared, as two big-endian bytes, or nothing
    when that is zero (classic EIFs: always nothing);
  * a signature section would add PCR8; zdr EIFs are unsigned, so one is reported as an error;
  * crc32 is zlib CRC-32 over header[0:544] and every section header and data in index order.

--strict additionally requires the zdr layout: flags 0, sections exactly [kernel, cmdline,
metadata?, ramdisk+] with no signature, a bzImage kernel section with no trailing bytes after the
image its setup header declares, no EFI stub, a printable cmdline, ramdisk0 starting with the
/.zdr-eif newc entry, and a valid CRC. Exit status 1 on any strict failure.
"""
import argparse
import hashlib
import json
import struct
import sys
import zlib

TYPES = {0: 'invalid', 1: 'kernel', 2: 'cmdline', 3: 'ramdisk', 4: 'signature', 5: 'metadata'}
HDR = struct.Struct('>4sHHQQHH32Q32QII')
assert HDR.size == 548
SEC = struct.Struct('>HHQ')


def sha384(b):
    return hashlib.sha384(b).digest()


def tpm_extend_zero(stream_digest):
    return hashlib.sha384(b'\x00' * 48 + stream_digest).hexdigest()


def bzimage_info(k):
    """Boot protocol facts of a bzImage (Documentation/arch/x86/boot.rst)."""
    info = {}
    if len(k) < 0x260 or k[0x202:0x206] != b'HdrS':
        return {'is_bzimage': False}
    setup_sects = k[0x1f1] or 4
    syssize = struct.unpack_from('<I', k, 0x1f4)[0]
    version = struct.unpack_from('<H', k, 0x206)[0]
    loadflags = k[0x211]
    xloadflags = struct.unpack_from('<H', k, 0x236)[0]
    declared = (setup_sects + 1) * 512 + syssize * 16
    info.update({'is_bzimage': True, 'boot_protocol': '%d.%02d' % (version >> 8, version & 0xff),
                 'setup_sects': setup_sects, 'syssize_paragraphs': syssize,
                 'declared_size': declared, 'section_size': len(k),
                 'trailing_bytes': len(k) - declared, 'loadflags': loadflags,
                 'xloadflags': xloadflags,
                 # XLF_EFI_HANDOVER_32/64 and XLF_EFI_KEXEC: set only with the EFI stub.
                 'efi_stub': bool(xloadflags & (0x4 | 0x8 | 0x10))})
    return info


def analyse(path):
    data = open(path, 'rb').read()
    errors, warnings = [], []
    if len(data) < HDR.size:
        raise SystemExit(f'zdr-pcr: {path}: shorter than an EIF header')
    f = HDR.unpack_from(data, 0)
    magic, version, flags, mem, cpus, _res, nsec = f[:7]
    offs, sizes = f[7:39], f[39:71]
    crc_stored = f[72]
    if magic != b'.eif':
        raise SystemExit(f'zdr-pcr: {path}: bad magic {magic!r}')
    if nsec > 32:
        raise SystemExit(f'zdr-pcr: {path}: {nsec} sections > 32')
    crc = zlib.crc32(data[:HDR.size - 4])
    sections = []
    for i in range(nsec):
        o = offs[i]
        if o + SEC.size > len(data):
            raise SystemExit(f'zdr-pcr: section {i} header out of bounds')
        stype, sflags, ssize = SEC.unpack_from(data, o)
        start, end = o + SEC.size, o + SEC.size + ssize
        if end > len(data):
            raise SystemExit(f'zdr-pcr: section {i} data out of bounds')
        if ssize != sizes[i]:
            errors.append(f'section {i}: header size {sizes[i]} != section header size {ssize}')
        if sflags != 0:
            errors.append(f'section {i}: section flags {sflags:#x} != 0')
        body = data[start:end]
        crc = zlib.crc32(data[o:end], crc)
        sections.append({'index': i, 'type': TYPES.get(stype, f'unknown({stype})'), 'offset': o,
                         'size': ssize, 'sha384': hashlib.sha384(body).hexdigest(), '_body': body})
    kinds = [s['type'] for s in sections]
    kernel = [s for s in sections if s['type'] == 'kernel']
    cmdl = [s for s in sections if s['type'] == 'cmdline']
    rds = [s for s in sections if s['type'] == 'ramdisk']
    if len(kernel) != 1 or len(cmdl) != 1 or not rds:
        raise SystemExit(f'zdr-pcr: need exactly one kernel, one cmdline and >=1 ramdisk, got {kinds}')
    if any(t == 'signature' for t in kinds):
        errors.append('signature section present: PCR8 is not computed and zdr EIFs are unsigned')

    h0, h1, h2 = hashlib.sha384(), hashlib.sha384(), hashlib.sha384()
    first_rd = True
    for s in sections:
        if s['type'] in ('kernel', 'cmdline'):
            h0.update(s['_body'])
            h1.update(s['_body'])
        elif s['type'] == 'ramdisk':
            h0.update(s['_body'])
            (h1 if first_rd else h2).update(s['_body'])
            first_rd = False
    fold = flags & ~0x1
    if fold:
        h0.update(struct.pack('>H', fold))
    pcrs = {'PCR0': tpm_extend_zero(h0.digest()), 'PCR1': tpm_extend_zero(h1.digest()),
            'PCR2': tpm_extend_zero(h2.digest())}

    kinfo = bzimage_info(kernel[0]['_body'])
    cbytes = cmdl[0]['_body']
    try:
        ctext = cbytes.decode('ascii')
        printable = all(0x20 <= c < 0x7f for c in cbytes)
    except UnicodeDecodeError:
        ctext, printable = None, False

    if flags != 0:
        warnings.append(f'header flags {flags:#06x} != 0 (QEMU nitro-enclave refuses non-zero flags)')
    strict = []
    want = ['kernel', 'cmdline'] + (['metadata'] if 'metadata' in kinds else []) + ['ramdisk'] * len(rds)
    if kinds != want:
        strict.append(f'section order {kinds} is not {want}')
    if flags != 0:
        strict.append('flags != 0')
    if crc != crc_stored:
        strict.append(f'crc32 {crc:#010x} != stored {crc_stored:#010x}')
    if not kinfo.get('is_bzimage'):
        strict.append('kernel section is not a bzImage')
    elif kinfo['trailing_bytes'] != 0:
        strict.append(f"kernel section has {kinfo['trailing_bytes']} bytes beyond the declared bzImage")
    elif kinfo['efi_stub']:
        strict.append('bzImage has the EFI stub')
    if not printable:
        strict.append('cmdline section is not printable ASCII')
    rd0 = rds[0]['_body']
    if not (rd0[:6] == b'070701' and rd0[110:119] == b'.zdr-eif\x00'):
        strict.append('ramdisk0 does not start with a newc entry named .zdr-eif (the marker)')

    for s in sections:
        del s['_body']
    return {
        'tool': 'zdr-pcr/v1', 'eif': path, 'eif_size': len(data),
        'eif_sha256': hashlib.sha256(data).hexdigest(), 'eif_sha384': hashlib.sha384(data).hexdigest(),
        'header': {'version': version, 'flags': flags, 'default_mem': mem, 'default_cpus': cpus,
                   'num_sections': nsec, 'crc32_stored': crc_stored, 'crc32_computed': crc,
                   'crc_ok': crc == crc_stored},
        'sections': sections, 'kernel': kinfo,
        'cmdline': {'text': ctext, 'length': len(cbytes), 'printable_ascii': printable,
                    'sha384': hashlib.sha384(cbytes).hexdigest()},
        'pcrs': pcrs, 'pcr0_equals_pcr1': pcrs['PCR0'] == pcrs['PCR1'],
        'pcr2_is_empty_constant': pcrs['PCR2'] == tpm_extend_zero(sha384(b'')),
        'errors': errors, 'warnings': warnings, 'strict_failures': strict,
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('eif')
    ap.add_argument('--json')
    ap.add_argument('--strict', action='store_true')
    a = ap.parse_args()
    r = analyse(a.eif)
    out = json.dumps(r, indent=1, sort_keys=True) + '\n'
    if a.json:
        with open(a.json, 'w', encoding='utf-8') as f:
            f.write(out)
    else:
        sys.stdout.write(out)
    bad = r['errors'] + (r['strict_failures'] if a.strict else [])
    for e in bad:
        print('zdr-pcr: FAIL', e, file=sys.stderr)
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main())
