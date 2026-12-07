#!/usr/bin/env -S python3 -I
"""Check that every assignment of a Kconfig fragment survived into the final .config.

    check-config.py --fragment ALLCONFIG --config .config [--refused refused.toml] [--json OUT]

The fragment is the file passed as KCONFIG_ALLCONFIG (the composed zdr.config + overlays + generated
lines). For each symbol the last assignment in the fragment wins, as in Kconfig itself. A requirement
`# CONFIG_X is not set` (or `CONFIG_X=n`) holds when the final .config has X unset or absent; any
other requirement must match the final value exactly. Exit status 1 on any mismatch.

refused.toml lists options we want but Kconfig cannot give (with the reason). Each must NOT appear
in the fragment, and each is checked to be still refused, so the list cannot go stale silently.
"""
import argparse
import json
import re
import sys
import tomllib

SET = re.compile(r'^(CONFIG_[A-Za-z0-9_]+)=(.*)$')
UNSET = re.compile(r'^# (CONFIG_[A-Za-z0-9_]+) is not set$')


def parse(path, last_wins=True):
    vals, order = {}, []
    with open(path, encoding='utf-8') as f:
        for lineno, raw in enumerate(f, 1):
            line = raw.rstrip('\n')
            m = SET.match(line)
            if m:
                k, v = m.group(1), m.group(2)
                v = 'n' if v == 'n' else v
            else:
                m = UNSET.match(line)
                if not m:
                    continue
                k, v = m.group(1), 'n'
            if k not in vals:
                order.append(k)
            vals[k] = (v, lineno)
    return vals, order


def final_value(cfg, k):
    return cfg[k][0] if k in cfg else 'n'


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--fragment', required=True)
    ap.add_argument('--config', required=True)
    ap.add_argument('--refused')
    ap.add_argument('--json')
    a = ap.parse_args()

    want, order = parse(a.fragment)
    cfg, _ = parse(a.config)
    failures, checked = [], []
    for k in order:
        v, lineno = want[k]
        got = final_value(cfg, k)
        ok = got == v
        checked.append({'symbol': k, 'want': v, 'got': got, 'ok': ok})
        if not ok:
            failures.append({'symbol': k, 'want': v, 'got': got, 'fragment_line': lineno})

    refused_report = []
    if a.refused:
        with open(a.refused, 'rb') as f:
            refused = tomllib.load(f).get('refused', [])
        for r in refused:
            k, v = r['symbol'], r['want']
            got = final_value(cfg, k)
            entry = {'symbol': k, 'want': v, 'got': got, 'still_refused': got != v,
                     'reason': r['reason']}
            refused_report.append(entry)
            if k in want:
                failures.append({'symbol': k, 'error': 'listed in refused.toml and in the fragment'})
            if got == v:
                failures.append({'symbol': k, 'error': 'refused.toml entry is no longer refused'})

    report = {
        'fragment': a.fragment, 'config': a.config,
        'checked': len(checked), 'failures': failures, 'refused': refused_report,
        'ok': not failures,
    }
    if a.json:
        with open(a.json, 'w', encoding='utf-8') as f:
            json.dump(report, f, indent=1, sort_keys=True)
            f.write('\n')
    for fl in failures:
        print('check-config: FAIL', json.dumps(fl, sort_keys=True), file=sys.stderr)
    print(f'check-config: {len(checked)} required assignments, {len(failures)} failures, '
          f'{len(refused_report)} documented refusals', file=sys.stderr)
    return 0 if not failures else 1


if __name__ == '__main__':
    sys.exit(main())
