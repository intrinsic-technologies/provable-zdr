#!/usr/bin/env bash
# One entry point: build the gate's EIF.
#
#   image/build.sh gate|gate-qemu NSM_MINOR [release|qemu-short]
#
# gate is the image for AWS Nitro; gate-qemu is the same image for QEMU's nitro-enclave machine.
# build-gate.sh, which this script runs, names the inputs and the outputs.
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
case ${1:-} in
  gate|gate-qemu) exec "$HERE/build-gate.sh" "$@" ;;
  *) echo "usage: image/build.sh gate|gate-qemu NSM_MINOR [release|qemu-short]" >&2; exit 2 ;;
esac
