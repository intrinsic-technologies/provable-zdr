#!/usr/bin/env bash
# Two clean, independent builds of one variant's bzImage (different output directories, fresh
# object trees), compared byte for byte. Writes build/image/kernel-repro-VARIANT.json.
#   image/kernel/repro-check.sh VARIANT INITRAMFS.cpio
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
REPO=$(cd "$HERE/../.." && pwd)
ZDR_BUILD=${ZDR_BUILD:-$REPO/build}
V=$1 CPIO=$(realpath "$2")
W=$ZDR_BUILD/image/kernel/repro-$V
rm -rf "$W"; mkdir -p "$W"
for run in a b; do
  start=$(date +%s)
  "$HERE/build-kernel.sh" "$V" "$CPIO" "$W/$run" > "$W/$run.log" 2>&1
  echo $(( $(date +%s) - start )) > "$W/$run.secs"
done
mkdir -p "$REPO/build/image"
python3 -I - "$W" "$V" "$CPIO" "$REPO/build/image/kernel-repro-$V.json" <<'EOF'
import hashlib, json, subprocess, sys
w, v, cpio, out = sys.argv[1:]
def h(p):
    b = open(p, 'rb').read()
    return {'sha256': hashlib.sha256(b).hexdigest(), 'size': len(b)}
def ver(cmd):
    return subprocess.run(cmd, capture_output=True, text=True).stdout.splitlines()[0]
runs = {r: {'bzImage': h(f'{w}/{r}/bzImage'), 'vmlinux': h(f'{w}/{r}/obj/vmlinux'),
            'config': h(f'{w}/{r}/config'), 'seconds': int(open(f'{w}/{r}.secs').read())}
        for r in ('a', 'b')}
json.dump({
    'variant': v, 'initramfs': {'path': cpio, **h(cpio)},
    'runs': runs,
    'bzImage_identical': runs['a']['bzImage'] == runs['b']['bzImage'],
    'vmlinux_identical': runs['a']['vmlinux'] == runs['b']['vmlinux'],
    'env': {'KBUILD_BUILD_TIMESTAMP': 'Thu Jan  1 00:00:00 UTC 1970', 'KBUILD_BUILD_USER': 'zdr',
            'KBUILD_BUILD_HOST': 'zdr-build', 'KBUILD_BUILD_VERSION': '1', 'SOURCE_DATE_EPOCH': '0',
            'LC_ALL': 'C', 'TZ': 'UTC', 'jobs': 12},
    'toolchain': {'gcc': ver(['gcc', '--version']), 'ld': ver(['ld', '--version']),
                  'make': ver(['make', '--version']), 'host_note': 'host toolchain (Ubuntu 24.04); the pinned builder image is image/builder'},
}, open(out, 'w'), indent=1, sort_keys=True)
EOF
python3 -I -c 'import json,sys; d=json.load(open(sys.argv[1])); print("identical:", d["bzImage_identical"], d["runs"]["a"]["bzImage"]["sha256"]); sys.exit(0 if d["bzImage_identical"] else 1)' "$REPO/build/image/kernel-repro-$V.json"
