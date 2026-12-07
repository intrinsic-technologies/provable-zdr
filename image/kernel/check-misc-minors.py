#!/usr/bin/env -S python3 -I
"""Derive the NSM's misc minor from the built kernel, instead of measuring it per platform.

    check-misc-minors.py --ksrc KSRC --obj OBJDIR --cmdline CMDLINE.builtin [--json OUT] [--self-test]

The gate image creates /dev/nsm as a fixed node 10:N, so N must be the minor the kernel gives the
NSM driver at boot. Linux 6.18 hands out dynamic misc minors from MISC_DYNAMIC_MINOR + 1 = 256
upward, in registration order (drivers/char/misc.c, misc_minor_alloc), and misc_register refuses a
fixed minor above 255. So N = 256 exactly when the NSM's is the first dynamic registration.

The evidence is the final OBJDIR/vmlinux, so every linked input counts (vmlinux.a and the lib.a
archives alike), and so do registrations from headers, macros and generated code:

  1. The allocator still starts at 256 and still refuses fixed minors above 255 (pinned source).
  2. Call sites (objdump): the only direct calls of misc_register are one each in hwrng_modinit,
     nsm_device_probe and vsock_init. A new caller fails, for example CONFIG_USERFAULTFD's
     /dev/userfaultfd or CONFIG_CPU_IDLE's /dev/cpu_dma_latency.
  3. hwrng_modinit passes rng_miscdev, whose minor field in vmlinux's data is HWRNG_MINOR (183):
     a fixed minor, so its earlier initcall (level 5) takes nothing from the dynamic range.
  4. The initcall table (the __initcall__kmod_* entries in address order): virtio_mmio_init,
     virtio_nsm_driver_init and vsock_init are all level 6, in that order. vsock_init calls
     misc_register itself, so /dev/vsock registers after the NSM driver's initcall. The NSM
     registers from nsm_device_probe, which the virtio bus runs when virtio_nsm_driver_init
     registers the driver (the device exists: virtio-mmio probed its platform devices first); the
     source must still show module_virtio_driver(virtio_nsm_driver) with .probe = nsm_device_probe.
     The NSM's own registration must be dynamic: nsm_device_probe passes &nsm->misc (lea OFF(%REG),%rdi)
     after storing 0xff (MISC_DYNAMIC_MINOR) into its minor field, and the source agrees.
  5. Nothing on the built-in command line makes driver probing asynchronous.

Not checked: calls of misc_register through a function pointer (the pinned source has none), and
that the platform presents the NSM device at boot (QEMU and Nitro both announce it only through
virtio_mmio.device= entries on the boot command line, which the built-in line repeats; the kernel
parses them before device_initcall). If the minor were wrong, the gate's open of /dev/nsm
would fail or reach another misc device, and the gate would pause before any secret arrives, since
only the NSM can produce a document the client accepts.
--self-test also applies thirteen mutations to the evidence from OBJDIR; each must fail.
"""
import argparse
import copy
import json
import re
import subprocess
import sys
from pathlib import Path

MISC_DYNAMIC_MINOR = 255  # a miscdevice with this minor asks for a dynamic one
FIRST_DYNAMIC_MINOR = 256
EXPECTED_CALLERS = {'hwrng_modinit': 1, 'nsm_device_probe': 1, 'vsock_init': 1}
LEVEL6_ORDER = ['virtio_mmio_init', 'virtio_nsm_driver_init', 'vsock_init']
FUNC = re.compile(r'^([0-9a-f]+) <([^>]+)>:$')
CALL = re.compile(r'^\s*([0-9a-f]+):\s+(call|jmp)\S*\s+[0-9a-f]+ <misc_register(\+0x[0-9a-f]+)?>')
ARG = re.compile(r'^\s*[0-9a-f]+:\s+mov\s+\$0x([0-9a-f]+),%rdi\b')
WINDOW = 12  # instructions kept before each call site
LEA_RDI = re.compile(r'^lea\s+(-?0x[0-9a-f]+)\((%r\w+)\),%rdi$')


def collect(obj, ksrc):
    """Gather the evidence from the built kernel and the pinned source."""
    syms = {}
    initcalls = []  # (address, symbol) for every __initcall__kmod_ entry
    for line in subprocess.run(['nm', '-n', 'vmlinux'], cwd=obj, check=True, capture_output=True,
                               text=True).stdout.splitlines():
        parts = line.split()
        if len(parts) == 3:
            syms.setdefault(parts[2], int(parts[0], 16))
            if parts[2].startswith('__initcall__kmod_'):
                initcalls.append((int(parts[0], 16), parts[2]))
    calls, fn, window = [], None, []
    dis = subprocess.Popen(['objdump', '-d', '--no-show-raw-insn', 'vmlinux'], cwd=obj,
                           stdout=subprocess.PIPE, text=True)
    for line in dis.stdout:
        m = FUNC.match(line.rstrip())
        if m:
            fn, window = m.group(2), []
        elif fn != 'misc_register' and CALL.match(line):
            a = ARG.match(window[-1]) if window else None
            calls.append({'function': fn, 'rdi': int(a.group(1), 16) if a else None,
                          'before': [w.split(':', 1)[1].strip() for w in window]})
        if line.strip() and not m:
            window = (window + [line])[-WINDOW:]
    if dis.wait() != 0:
        raise SystemExit('objdump failed')
    rng = syms.get('rng_miscdev')
    rng_minor = None
    if rng is not None:
        out = subprocess.run(['objdump', '-s', f'--start-address={rng:#x}', f'--stop-address={rng + 4:#x}',
                              'vmlinux'], cwd=obj, check=True, capture_output=True, text=True).stdout
        row = [ln for ln in out.splitlines() if ln.strip().startswith(f'{rng:x}')]
        if row:
            rng_minor = int.from_bytes(bytes.fromhex(row[0].split()[1]), 'little')
    return {
        'header': (ksrc / 'include/linux/miscdevice.h').read_text(),
        'allocator': (ksrc / 'drivers/char/misc.c').read_text(),
        'nsm_src': (ksrc / 'drivers/misc/nsm.c').read_text(),
        'calls': calls, 'initcalls': initcalls, 'rng_miscdev': rng, 'rng_minor': rng_minor,
    }


def level_of(initcalls, fn):
    """(index, level) of fn's initcall entry: __initcall__kmod_<mod>__<n>_<line>_<fn><level>."""
    pat = re.compile(r'^__initcall__kmod_\w+?__\d+_\d+_' + re.escape(fn) + r'(\d+s?|early|rootfs)$')
    hits = [(i, m.group(1)) for i, (_, s) in enumerate(initcalls) if (m := pat.match(s))]
    return hits[0] if len(hits) == 1 else (None, None)


# General-purpose registers: name -> (64-bit family, width in bytes).
GPR = {}
for _r in ('rax', 'rbx', 'rcx', 'rdx'):
    GPR.update({_r: (_r, 8), 'e' + _r[1:]: (_r, 4), _r[1:]: (_r, 2), _r[1] + 'l': (_r, 1), _r[1] + 'h': (_r, 1)})
for _r in ('rsi', 'rdi', 'rbp', 'rsp'):
    GPR.update({_r: (_r, 8), 'e' + _r[1:]: (_r, 4), _r[1:]: (_r, 2), _r[1:] + 'l': (_r, 1)})
for _n in range(8, 16):
    GPR.update({f'r{_n}': (f'r{_n}', 8), f'r{_n}d': (f'r{_n}', 4), f'r{_n}w': (f'r{_n}', 2), f'r{_n}b': (f'r{_n}', 1)})
WIDTH = {'b': 1, 'w': 2, 'l': 4, 'q': 8}
# The only instruction forms accepted between the lea and the call (AT&T, objdump spacing collapsed):
STORE_IMM = re.compile(r'^mov([bwlq]) \$-?0x[0-9a-f]+,(-?0x[0-9a-f]+)?\(%(\w+)\)$')   # store an immediate
STORE_REG = re.compile(r'^mov %(\w+),(-?0x[0-9a-f]+)?\(%(\w+)\)$')                   # store a register
REG_WRITE = re.compile(r'^mov[lq]? (?:\$-?0x[0-9a-f]+|%(\w+)),%(\w+)$')                # write a register


def nsm_passes_dynamic(before):
    """Fail-closed check that nsm_device_probe hands misc_register a miscdevice whose minor is
    MISC_DYNAMIC_MINOR. The last write to %rdi must be `lea OFF(%REG),%rdi`. From there to the call
    every instruction must be one of three plain mov forms: an immediate or a general-purpose
    register stored at OFF2(%REG), or a write to a general-purpose register other than %rdi and %REG
    (any width). Nothing else is accepted: no other mnemonic, no SIMD, no implicit operands, no other
    base or index register. Store widths come from the suffix or the source register. The last store
    overlapping the 4-byte minor field at OFF must be `movl $0xff,OFF(%REG)`. Any other code layout
    fails, even if it would be correct."""
    lea = [i for i, ins in enumerate(before) if LEA_RDI.match(ins)]
    if not lea:
        return False
    i = lea[-1]
    off_s, reg_s = LEA_RDI.match(before[i]).groups()
    reg, off = reg_s[1:], int(off_s, 16)
    if GPR.get(reg, (None,))[0] != reg or reg == 'rdi':
        return False
    protected = {'rdi', reg}
    minor_store = None
    for raw in before[i + 1:]:
        ins = re.sub(r'\s+', ' ', raw.strip())
        if m := STORE_IMM.match(ins):
            size, disp, base = WIDTH[m.group(1)], m.group(2), m.group(3)
        elif m := STORE_REG.match(ins):
            src, disp, base = m.group(1), m.group(2), m.group(3)
            if src not in GPR or GPR[src][0] in protected:
                return False
            size = GPR[src][1]
        elif m := REG_WRITE.match(ins):
            src, dst = m.group(1), m.group(2)
            if dst not in GPR or GPR[dst][0] in protected or (src is not None and (src not in GPR or GPR[src][0] in protected)):
                return False
            continue
        else:
            return False
        if base != reg:
            return False
        start = int(disp or '0', 16)
        if start < off + 4 and off < start + size:
            minor_store = ins
    return minor_store == f'movl $0xff,{off_s}({reg_s})'


def check(ev, cmdline):
    failures = []
    if not re.search(r'^#define MISC_DYNAMIC_MINOR\s+255$', ev['header'], re.M):
        failures.append('MISC_DYNAMIC_MINOR is no longer 255')
    if not re.search(r'if \(minor == MISC_DYNAMIC_MINOR\) \{\s*/\* allocate free id \*/\s*'
                     r'ret = ida_alloc_range\(&misc_minors_ida, MISC_DYNAMIC_MINOR \+ 1,', ev['allocator']):
        failures.append('misc_minor_alloc no longer allocates dynamic minors from MISC_DYNAMIC_MINOR + 1')
    if not re.search(r'if \(misc->minor > MISC_DYNAMIC_MINOR\) \{[^}]*return -EINVAL;', ev['allocator']):
        failures.append('misc_register no longer refuses fixed minors above MISC_DYNAMIC_MINOR')

    counts = {}
    for c in ev['calls']:
        counts[c['function']] = counts.get(c['function'], 0) + 1
    if counts != EXPECTED_CALLERS:
        failures.append(f'direct calls of misc_register by function are {counts}, expected {EXPECTED_CALLERS}; '
                        'review any new caller before extending EXPECTED_CALLERS')
    hw = [c for c in ev['calls'] if c['function'] == 'hwrng_modinit']
    if not (len(hw) == 1 and ev['rng_miscdev'] is not None and hw[0]['rdi'] == ev['rng_miscdev']):
        failures.append('hwrng_modinit does not pass rng_miscdev to misc_register')
    if ev['rng_minor'] is None or not ev['rng_minor'] < MISC_DYNAMIC_MINOR:
        failures.append(f'rng_miscdev.minor is {ev["rng_minor"]}, not a fixed minor (below MISC_DYNAMIC_MINOR, 255)')

    nsm = [c for c in ev['calls'] if c['function'] == 'nsm_device_probe']
    if not (len(nsm) == 1 and nsm_passes_dynamic(nsm[0]['before'])):
        failures.append('nsm_device_probe does not visibly pass a miscdevice whose minor is MISC_DYNAMIC_MINOR')
    if not re.search(r'nsm->misc = \(struct miscdevice\) \{\s*\.minor\s*=\s*MISC_DYNAMIC_MINOR,', ev['nsm_src']) \
            or len(re.findall(r'\bmisc_register\s*\(', ev['nsm_src'])) != 1 \
            or 'misc_register(&nsm->misc)' not in ev['nsm_src']:
        failures.append('drivers/misc/nsm.c no longer registers nsm->misc once with MISC_DYNAMIC_MINOR')

    pos = {fn: level_of(ev['initcalls'], fn) for fn in LEVEL6_ORDER}
    if any(lvl != '6' for _, lvl in pos.values()):
        failures.append(f'initcall levels {{fn: (index, level)}} are {pos}; expected level 6 for each')
    elif not pos[LEVEL6_ORDER[0]][0] < pos[LEVEL6_ORDER[1]][0] < pos[LEVEL6_ORDER[2]][0]:
        failures.append(f'initcall order is {pos}; expected {" < ".join(LEVEL6_ORDER)}')
    if not (re.search(r'^module_virtio_driver\(virtio_nsm_driver\);$', ev['nsm_src'], re.M)
            and re.search(r'\.probe\s*=\s*nsm_device_probe\b', ev['nsm_src'])):
        failures.append('drivers/misc/nsm.c no longer registers nsm_device_probe through module_virtio_driver')
    if 'driver_async_probe' in cmdline:
        failures.append('the built-in command line sets driver_async_probe')
    return failures, pos, counts


def self_test(ev, cmdline):
    """Each mutation of the real evidence must fail; the evidence itself must pass."""
    def m_new_caller(e):
        e['calls'].append({'function': 'userfaultfd_init', 'rdi': None})
    def m_second_nsm(e):
        e['calls'].append({'function': 'nsm_device_probe', 'rdi': None})
    def m_hwrng_dynamic(e):
        e['rng_minor'] = 255
    def m_vsock_first(e):
        i = next(k for k, (_, s) in enumerate(e['initcalls']) if s.endswith('_vsock_init6'))
        j = next(k for k, (_, s) in enumerate(e['initcalls']) if s.endswith('_virtio_nsm_driver_init6'))
        e['initcalls'][i], e['initcalls'][j] = e['initcalls'][j], e['initcalls'][i]
    def m_async(_):
        pass
    def m_nsm_fixed_binary(e):
        c = next(c for c in e['calls'] if c['function'] == 'nsm_device_probe')
        c['before'] = [re.sub(r'^movl\s+\$0xff,', 'movl $0x7f,', ins) for ins in c['before']]
    def m_nsm_insert(e, ins):
        c = next(c for c in e['calls'] if c['function'] == 'nsm_device_probe')
        k = next(k for k, x in enumerate(c['before']) if x.startswith('movl') and '$0xff,' in x)
        c['before'].insert(k + 1, ins)
    def m_nsm_store_via_rdi(e):
        m_nsm_insert(e, 'movl   $0x7f,(%rdi)')
    def m_nsm_store_via_alias(e):
        m_nsm_insert(e, 'movl   $0x7f,0x50(%r12)')
    def m_nsm_subregister_write(e):
        m_nsm_insert(e, 'mov    %eax,%ebx')
    def m_nsm_implicit_store(e):
        m_nsm_insert(e, 'maskmovdqu %xmm0,%xmm1')
    def m_nsm_implicit_reg_write(e):
        m_nsm_insert(e, 'cpuid')
    def m_nsm_wide_store(e):
        m_nsm_insert(e, 'movdqu %xmm0,0x47(%rbx)')
    def m_nsm_fixed_source(e):
        e['nsm_src'] = e['nsm_src'].replace('.minor\t= MISC_DYNAMIC_MINOR,', '.minor\t= 127,')
    cases = [('control', None, cmdline), ('new caller', m_new_caller, cmdline),
             ('second NSM registration', m_second_nsm, cmdline), ('hwrng minor 255', m_hwrng_dynamic, cmdline),
             ('vsock initcall before nsm', m_vsock_first, cmdline),
             ('nsm fixed minor (binary)', m_nsm_fixed_binary, cmdline),
             ('nsm fixed minor (source)', m_nsm_fixed_source, cmdline),
             ('nsm minor overwritten via %rdi', m_nsm_store_via_rdi, cmdline),
             ('nsm minor overwritten via another base', m_nsm_store_via_alias, cmdline),
             ('nsm base register changed via %ebx', m_nsm_subregister_write, cmdline),
             ('nsm implicit store (maskmovdqu)', m_nsm_implicit_store, cmdline),
             ('nsm implicit register write (cpuid)', m_nsm_implicit_reg_write, cmdline),
             ('nsm 16-byte store over the minor (movdqu)', m_nsm_wide_store, cmdline),
             ('async probe', m_async, cmdline + ' driver_async_probe=*')]
    ok = True
    for name, mutate, line in cases:
        e = copy.deepcopy(ev)
        if mutate:
            mutate(e)
        failures, _, _ = check(e, line)
        good = (not failures) if mutate is None and line == cmdline else bool(failures)
        ok &= good
        print(f'self-test {name}: {"ok" if good else "WRONG"} ({failures[0] if failures else "passes"})')
    return ok


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('--ksrc', required=True, type=Path)
    ap.add_argument('--obj', required=True, type=Path)
    ap.add_argument('--cmdline', required=True, type=Path)
    ap.add_argument('--json', type=Path)
    ap.add_argument('--self-test', action='store_true')
    a = ap.parse_args()
    ev = collect(a.obj, a.ksrc)
    cmdline = a.cmdline.read_text()
    if a.self_test:
        return 0 if self_test(ev, cmdline) else 1
    failures, pos, counts = check(ev, cmdline)
    report = {
        'nsm_minor': FIRST_DYNAMIC_MINOR if not failures else None,
        'misc_register_calls': counts,
        'rng_miscdev_minor': ev['rng_minor'],
        'level6_initcalls': {fn: {'index': i, 'level': lvl} for fn, (i, lvl) in pos.items()},
        'failures': failures,
    }
    if a.json:
        a.json.write_text(json.dumps(report, indent=2) + '\n')
    for f in failures:
        print(f'check-misc-minors: {f}', file=sys.stderr)
    if failures:
        return 1
    print(f'check-misc-minors: NSM is the first dynamic misc device: minor {FIRST_DYNAMIC_MINOR} '
          f'(misc_register called once each by {", ".join(counts)}; rng_miscdev minor {ev["rng_minor"]}; '
          f'level 6 order {" < ".join(LEVEL6_ORDER)})')
    return 0


if __name__ == '__main__':
    sys.exit(main())
