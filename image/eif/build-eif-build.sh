#!/usr/bin/env bash
# Build eif_build at the pinned commit with the committed Cargo.lock (image/eif/eif_build.Cargo.lock).
#   image/eif/build-eif-build.sh      -> $ZDR_BUILD/image/eif-target/release/eif_build
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
. "$HERE/pin.env"
ZDR_BUILD=${ZDR_BUILD:-$HERE/../../build}
G=$ZDR_BUILD/image/dl/git/aws-nitro-enclaves-image-format
S=$ZDR_BUILD/image/src/aws-nitro-enclaves-image-format
if [ ! -d "$G/.git" ]; then mkdir -p "$(dirname "$G")"; git clone -q "$EIF_URL" "$G"; fi
git -C "$G" cat-file -e "$EIF_COMMIT^{commit}" 2>/dev/null || git -C "$G" fetch -q origin
rm -rf "$S"; mkdir -p "$S"
git -C "$G" archive "$EIF_COMMIT" | tar -x -C "$S"
cp "$HERE/eif_build.Cargo.lock" "$S/Cargo.lock"
cd "$S"
CARGO_TARGET_DIR=$ZDR_BUILD/image/eif-target cargo +1.98.1 build --locked --release -p eif_build
sha256sum "$ZDR_BUILD/image/eif-target/release/eif_build"
