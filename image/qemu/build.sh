#!/usr/bin/env bash
# Build the local nitro-enclave stand-in image: QEMU (pinned release, signature-verified) and
# vhost-device-vsock (pinned tag, with the parent-CID-3 patch), both compiled inside Docker.
#
#   image/qemu/build.sh            # downloads (if needed), verifies, builds $IMAGE_TAG
#
# Downloads go to $ZDR_BUILD/image/dl/<name>/ (one new directory per download). Nothing is
# passed to Docker before its signature and sha256 have been checked against versions.env.
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
REPO=$(cd "$HERE/../.." && pwd)
# shellcheck source=versions.env
. "$HERE/versions.env"
ZDR_BUILD=${ZDR_BUILD:-$REPO/build}
DL=$ZDR_BUILD/image/dl
CTX=$ZDR_BUILD/image/qemu-ctx
EVID=$ZDR_BUILD/image/qemu
export GNUPGHOME=${GNUPGHOME:-$ZDR_BUILD/image/gnupg}
mkdir -p -m 700 "$GNUPGHOME"
mkdir -p "$DL" "$EVID"

die() { echo "build.sh: $*" >&2; exit 1; }

fetch_key() { # fingerprint
  gpg --batch --list-keys "$1" >/dev/null 2>&1 ||
    gpg --batch --keyserver hkps://keyserver.ubuntu.com --recv-keys "$1"
}
verify_sig() { # sigfile datafile expected-fpr
  local got
  got=$(gpg --batch --status-fd 1 --verify "$1" "$2" 2>/dev/null | awk '$2=="VALIDSIG"{print $3}')
  [ "$got" = "$3" ] || die "signature on $2: got signer '$got', want $3"
}
verify_sha() { # file sha256
  echo "$2  $1" | sha256sum -c --quiet - || die "sha256 mismatch: $1"
}

# --- QEMU release tarball
fetch_key "$QEMU_SIGNER_FPR"
QD=$DL/qemu
if [ ! -f "$QD/qemu-$QEMU_VERSION.tar.xz" ]; then
  mkdir -p "$QD"
  curl -sSfL -o "$QD/qemu-$QEMU_VERSION.tar.xz" "https://download.qemu.org/qemu-$QEMU_VERSION.tar.xz"
  curl -sSfL -o "$QD/qemu-$QEMU_VERSION.tar.xz.sig" "https://download.qemu.org/qemu-$QEMU_VERSION.tar.xz.sig"
fi
verify_sig "$QD/qemu-$QEMU_VERSION.tar.xz.sig" "$QD/qemu-$QEMU_VERSION.tar.xz" "$QEMU_SIGNER_FPR"
verify_sha "$QD/qemu-$QEMU_VERSION.tar.xz" "$QEMU_SHA256"

# --- Rust component tarballs
fetch_key "$RUST_SIGNER_FPR"
RD=$DL/rust-$RUST_VERSION
for c in rustc cargo rust-std; do
  f=$c-$RUST_VERSION-x86_64-unknown-linux-gnu.tar.xz
  if [ ! -f "$RD/$f" ]; then
    mkdir -p "$RD"
    curl -sSfL -o "$RD/$f" "https://static.rust-lang.org/dist/$f"
    curl -sSfL -o "$RD/$f.asc" "https://static.rust-lang.org/dist/$f.asc"
  fi
  verify_sig "$RD/$f.asc" "$RD/$f" "$RUST_SIGNER_FPR"
done
verify_sha "$RD/rustc-$RUST_VERSION-x86_64-unknown-linux-gnu.tar.xz" "$RUSTC_SHA256"
verify_sha "$RD/cargo-$RUST_VERSION-x86_64-unknown-linux-gnu.tar.xz" "$CARGO_SHA256"
verify_sha "$RD/rust-std-$RUST_VERSION-x86_64-unknown-linux-gnu.tar.xz" "$RUST_STD_SHA256"

# --- vhost-device at the pinned tag (the commit is checked, not just the tag name)
VG=$DL/git/vhost-device
if [ ! -d "$VG/.git" ]; then
  mkdir -p "$DL/git"
  git clone -q "$VHOST_DEVICE_URL" "$VG"
fi
got=$(git -C "$VG" rev-parse "$VHOST_DEVICE_TAG^{commit}")
[ "$got" = "$VHOST_DEVICE_COMMIT" ] || die "tag $VHOST_DEVICE_TAG is $got, want $VHOST_DEVICE_COMMIT"

# --- assemble a fresh build context
rm -rf "$CTX"
mkdir -p "$CTX/rust" "$CTX/patches"
cp "$QD/qemu-$QEMU_VERSION.tar.xz" "$CTX/"
cp "$RD"/*-"$RUST_VERSION"-x86_64-unknown-linux-gnu.tar.xz "$CTX/rust/"
git -C "$VG" archive --format=tar --prefix=vhost-device/ "$VHOST_DEVICE_COMMIT" > "$CTX/vhost-device.tar"
cp "$HERE"/patches/*.patch "$CTX/patches/"
cp "$HERE/Dockerfile" "$CTX/Dockerfile"
cp /etc/ssl/certs/ca-certificates.crt "$CTX/ca.crt"

DOCKER_BUILDKIT=1 docker build --progress=plain \
  --build-arg BASE_IMAGE="$BASE_IMAGE" --build-arg APT_SNAPSHOT="$APT_SNAPSHOT" \
  --build-arg QEMU_VERSION="$QEMU_VERSION" --build-arg RUST_VERSION="$RUST_VERSION" \
  --target runtime -t "$IMAGE_TAG" "$CTX"

# --- record what was built (structured)
iid=$(docker image inspect "$IMAGE_TAG" --format '{{.Id}}')
size=$(docker image inspect "$IMAGE_TAG" --format '{{.Size}}')
qv=$(docker run --rm "$IMAGE_TAG" qemu-system-x86_64 --version | head -1)
vv=$(docker run --rm "$IMAGE_TAG" vhost-device-vsock --version | head -1)
ne=$(docker run --rm "$IMAGE_TAG" qemu-system-x86_64 -machine help | grep '^nitro-enclave ' || true)
python3 -I - "$EVID/docker-image.json" <<EOF
import json, sys
json.dump({
  "image_tag": "$IMAGE_TAG", "image_id": "$iid", "image_size_bytes": int("$size"),
  "base_image": "$BASE_IMAGE", "apt_snapshot": "$APT_SNAPSHOT",
  "qemu": {"version": "$QEMU_VERSION", "sha256": "$QEMU_SHA256", "signer": "$QEMU_SIGNER_FPR",
           "reports": "$qv", "machine": "$ne"},
  "vhost_device_vsock": {"tag": "$VHOST_DEVICE_TAG", "commit": "$VHOST_DEVICE_COMMIT",
           "patches": ["vhost-device-vsock-parent-cid3.patch"], "reports": "$vv"},
  "rust": {"version": "$RUST_VERSION", "signer": "$RUST_SIGNER_FPR"},
}, open(sys.argv[1], "w"), indent=1, sort_keys=True)
EOF
echo "built $IMAGE_TAG ($iid)"
