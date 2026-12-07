#!/usr/bin/env bash
# Build the gate image: the kernel, the gate as /init, the engine and the tokenizer.
# image/build-gate.sh gate[-qemu] NSM_MINOR [release|qemu-short]
# NSM_MINOR is the minor of the /dev/nsm node. It must equal the minor the kernel build derives
# (image/kernel/check-misc-minors.py: 256 for the pinned config, on QEMU and Nitro alike). Only a
# value measured on the target platform may differ, and then GATE_NSM_MINOR_MEASURED=NSM_MINOR.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(dirname "$here")
variant=${1:?expected gate or gate-qemu}
case "$variant" in gate|gate-qemu) ;; *) exit 2;; esac
minor=${2:?supply the NSM minor (256 for the pinned kernel)}
mode=${3:-release}
case "$variant/$mode" in gate/release|gate-qemu/release|gate-qemu/qemu-short) ;; *) echo "invalid platform/build combination" >&2; exit 2;; esac
name=$variant
if [[ $mode == qemu-short ]]; then name=$variant-short; fi
tokenizer="$repo/third_party/llama2.c/tokenizer.bin"
# A release image holds the proved bytes and no others (proofs/program/, README.md):
# - /init is proofs/program/zdr-gate.elf. If GATE_ELF_DIR is set, the gate supplied there is
#   checked against its .sha256 file and must be byte-identical to the proved file.
# - /engine is proofs/program/runq.elf.
# qemu-short is a test image and is left as it was: it packs zdr-gate-qemu-short, a gate built
# with the qemu-short feature (a 5 s slot), which no proof covers, and build/llama2c/runq.
if [[ $mode == release ]]; then
  init="$repo/proofs/program/zdr-gate.elf"
  engine="$repo/proofs/program/runq.elf"
  echo "70e874cbb93e2cf933db5d0b169c7b1fb1bbb4afe1ae4bb6fa87850f3654346f  $init" | sha256sum --check --strict
  echo "28259211e3d962239f41167df11613b8f184d39a1d458b6d32f0dfa5c4ff3cd4  $engine" | sha256sum --check --strict
  if [[ -n ${GATE_ELF_DIR:-} ]]; then
    supplied="$GATE_ELF_DIR/zdr-gate-release"
    (cd "$GATE_ELF_DIR" && sha256sum --check --strict zdr-gate-release.sha256)
    if ! cmp -s "$supplied" "$init"; then
      echo "$supplied is not byte-identical to the proved gate $init." \
        "A release image holds only the proved gate: unset GATE_ELF_DIR to pack it." \
        "README.md (Build the gate) says how a build reproduces the proved file." >&2
      exit 1
    fi
  fi
else
  elfdir=${GATE_ELF_DIR:-"$repo/build/gate"}
  init="$elfdir/zdr-gate-$mode"
  (cd "$elfdir" && sha256sum --check --strict "zdr-gate-$mode.sha256")
  engine="$repo/build/llama2c/runq"
  (cd "$(dirname "$engine")" && echo '28259211e3d962239f41167df11613b8f184d39a1d458b6d32f0dfa5c4ff3cd4  runq' | sha256sum -c)
fi
out=${GATE_IMAGE_DIR:-"$repo/build/image/$name"}
mkdir -p "$out"
# Share an object tree across variants to reuse compatible objects. Keep final outputs per image.
kernel=${GATE_KERNEL_DIR:-"$out/kernel"}

(cd "$(dirname "$tokenizer")" && echo '50a52ef822ee9e83de5ce9d0be0a025a773d019437f58b5ff9dcafb063ece361  tokenizer.bin' | sha256sum -c)
python3 -I "$here/mkcpio.py" gate --file "/init=$init" --file "/engine=$engine" --file "/t=$tokenizer" \
  --nsm-minor "$minor" --out "$out/initramfs.cpio" --listing "$out/initramfs.json"
python3 -I "$here/mkcpio.py" marker --out "$out/marker.cpio" --listing "$out/marker.json"
"$here/kernel/build-kernel.sh" "$variant" "$out/initramfs.cpio" "$kernel"
derived=$(python3 -I -c 'import json,sys; print(json.load(open(sys.argv[1]))["nsm_minor"])' "$kernel/misc-minors.json")
if [[ $minor != "$derived" && ${GATE_NSM_MINOR_MEASURED:-} != "$minor" ]]; then
  echo "NSM minor $minor disagrees with the minor $derived derived from the kernel build; set" \
    "GATE_NSM_MINOR_MEASURED=$minor only for a value measured on the target platform" >&2
  exit 1
fi
"$here/mk-eif.sh" "$kernel/bzImage" "$kernel/cmdline.section" "$out/marker.cpio" "$out/$name.eif" "$name"
python3 -I "$here/zdr-pcr/zdr-pcr.py" --strict "$out/$name.eif" --json "$out/pcr.json"
xcheck=${ZDR_XCHECK:-"${ZDR_BUILD:-$repo/build}/image/xcheck-target/release/zdr-pcr-aws-xcheck"}
if [[ ! -x $xcheck ]]; then "$here/zdr-pcr/build-local-xcheck.sh"; fi
"$xcheck" "$out/$name.eif" > "$out/aws-pcr.json"
python3 -I - "$out/pcr.json" "$out/$name.eif.eif_build.json" "$out/aws-pcr.json" <<'PY'
import json, sys
ours, builder, reader = [json.load(open(p)) for p in sys.argv[1:]]
if not reader['crc_ok'] or any(not (builder[k] == reader['measurements'][k] == v) for k,v in ours['pcrs'].items()):
    sys.exit('EIF builder and independent PCR measurements disagree')
PY

for f in config cmdline.builtin cmdline.section check-config.json misc-minors.json; do cp "$kernel/$f" "$out/$f"; done
