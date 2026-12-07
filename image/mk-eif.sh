#!/usr/bin/env bash
# Assemble an EIF from a bzImage, the cmdline section and the marker ramdisk, with eif_build.
#   image/mk-eif.sh BZIMAGE CMDLINE_FILE MARKER.cpio OUT.eif NAME
# The cmdline section is the exact bytes of CMDLINE_FILE (no trailing newline; eif_build stores it
# without a NUL). Metadata is fixed (--build-time etc.), so the whole EIF file is reproducible, and
# PCR0/1/2 depend only on the three sections.
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
. "$HERE/eif/pin.env"
ZDR_BUILD=${ZDR_BUILD:-$HERE/../build}
EIF_BUILD=${EIF_BUILD:-$ZDR_BUILD/image/eif-target/release/eif_build}
[ $# -eq 5 ] || { echo "usage: $0 BZIMAGE CMDLINE_FILE MARKER.cpio OUT.eif NAME" >&2; exit 2; }
KERNEL=$1 CMDF=$2 MARKER=$3 OUT=$4 NAME=$5
[ -x "$EIF_BUILD" ] || "$HERE/eif/build-eif-build.sh"
cmdline=$(cat "$CMDF"; printf x); cmdline=${cmdline%x}
[ "$(printf '%s' "$cmdline" | wc -c)" = "$(wc -c < "$CMDF")" ] || { echo "cmdline file has NUL bytes" >&2; exit 1; }
case "$cmdline" in *$'\n'*) echo "cmdline file must not contain a newline" >&2; exit 1;; esac
"$EIF_BUILD" --kernel "$KERNEL" --cmdline "$cmdline" --ramdisk "$MARKER" --output "$OUT" \
  --name "$NAME" --version r0 --build-time "$EIF_BUILD_TIME" --build-tool eif_build \
  --build-tool-version "$EIF_COMMIT" --img-os linux --img-kernel 6.18.57 --algo sha384 \
  > "$OUT.eif_build.txt"
# eif_build prints "Output file: ..." and then the measurements as JSON.
sed -n '/^{/,$p' "$OUT.eif_build.txt" > "$OUT.eif_build.json"
rm -f "$OUT.eif_build.txt"
