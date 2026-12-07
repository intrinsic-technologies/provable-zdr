#!/usr/bin/env bash
# Build the existing PCR reader against the pinned source of eif_build. The source is cloned here if
# image/eif/build-eif-build.sh has not fetched it (it does not run when EIF_BUILD names a built eif_build).
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
source "$here/../eif/pin.env"
build=${ZDR_BUILD:-$here/../../build}/image
work="$build/gate-xcheck"
mkdir -p "$work/aws" "$work/check/src"
G=$build/dl/git/aws-nitro-enclaves-image-format
if [ ! -d "$G/.git" ]; then mkdir -p "$(dirname "$G")"; git clone -q "$EIF_URL" "$G"; fi
git -C "$G" cat-file -e "$EIF_COMMIT^{commit}" 2>/dev/null || git -C "$G" fetch -q origin
rm -rf "$work/aws"; mkdir -p "$work/aws"
git -C "$G" archive "$EIF_COMMIT" | tar -x -C "$work/aws"
cp "$here/aws-xcheck/src/main.rs" "$work/check/src/"
# The package bytes and the registry lock entries stay pinned. Only the AWS
# library's source changes from the git URL to its sibling archive.
sed '/^aws-nitro-enclaves-image-format = /c\aws-nitro-enclaves-image-format = { path = "../aws", default-features = false }' \
    "$here/aws-xcheck/Cargo.toml" > "$work/check/Cargo.toml"
sed '/^source = "git+https:\/\/github.com\/aws\/aws-nitro-enclaves-image-format.git/d' \
    "$here/aws-xcheck/Cargo.lock" > "$work/check/Cargo.lock"
CARGO_TARGET_DIR="$build/xcheck-target" cargo +1.98.1 build --manifest-path "$work/check/Cargo.toml" --release --locked -j4
