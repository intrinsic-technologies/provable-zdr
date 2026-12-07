#!/usr/bin/env bash
# Build the pinned builder image (image/builder/Dockerfile) from verified inputs only.
#
#   image/builder/build.sh [--repo DIR] [--evidence FILE]
#
# Downloads go to $AUDIT_BUILD/dl/<name>/ (one new directory per download), and nothing enters the
# Docker build context before its signature and sha256 have been checked against versions.env:
#   - the Rust channel manifest channel-rust-$RUST_VERSION.toml and every component tarball:
#     GPG signature by the Rust release key, sha256 equal to versions.env AND to the signed manifest;
#   - aws-nitro-enclaves-image-format: a fresh clone; EIF_COMMIT must exist and is exported with
#     git archive; the eif_build lockfile is the repository's image/eif/eif_build.Cargo.lock at
#     sha256 EIF_LOCK_SHA256.
# Writes a structured record of what was built (image id, size, the dpkg list, tool versions).
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
# shellcheck source=versions.env
. "$HERE/versions.env"
REPO=$(cd "$HERE/../.." && pwd)
AUDIT_BUILD=${AUDIT_BUILD:-$REPO/build/builder}
EVID=$AUDIT_BUILD/builder-image.json
while [ $# -gt 0 ]; do
  case "$1" in
    --repo) REPO=$(cd "$2" && pwd); shift 2 ;;
    --evidence) EVID=$2; shift 2 ;;
    *) echo "unknown option $1" >&2; exit 2 ;;
  esac
done
DL=$AUDIT_BUILD/dl
CTX=$AUDIT_BUILD/builder-ctx
export GNUPGHOME=$AUDIT_BUILD/gnupg
mkdir -p -m 700 "$GNUPGHOME"
mkdir -p "$DL"
die() { echo "builder/build.sh: $*" >&2; exit 1; }
fetch_key() { # fingerprint
  gpg --batch --list-keys "$1" >/dev/null 2>&1 ||
    gpg --batch --keyserver hkps://keyserver.ubuntu.com --recv-keys "$1" >/dev/null 2>&1 ||
    die "could not fetch key $1"
  local fp; fp=$(gpg --batch --with-colons --fingerprint "$1")
  grep -q "^fpr:::::::::$1:" <<< "$fp" || die "key $1: fingerprint mismatch"
}
verify_sig() { # sigfile datafile expected-fpr
  local got
  got=$(gpg --batch --status-fd 1 --verify "$1" "$2" 2>/dev/null | awk '$2=="VALIDSIG"{print $3}')
  [ "$got" = "$3" ] || die "signature on $2: got signer '$got', want $3"
}
verify_sha() { # file sha256
  echo "$2  $1" | sha256sum -c --quiet - || die "sha256 mismatch: $1"
}

# ---- Rust: the signed channel manifest, then each component
fetch_key "$RUST_SIGNER_FPR"
RD=$DL/rust-$RUST_VERSION
if [ ! -f "$RD/channel-rust-$RUST_VERSION.toml" ]; then
  mkdir -p "$RD"
  curl -sSfL -o "$RD/channel-rust-$RUST_VERSION.toml" "https://static.rust-lang.org/dist/channel-rust-$RUST_VERSION.toml"
  curl -sSfL -o "$RD/channel-rust-$RUST_VERSION.toml.asc" "https://static.rust-lang.org/dist/channel-rust-$RUST_VERSION.toml.asc"
fi
verify_sig "$RD/channel-rust-$RUST_VERSION.toml.asc" "$RD/channel-rust-$RUST_VERSION.toml" "$RUST_SIGNER_FPR"
for entry in $RUST_COMPONENTS; do
  name=${entry%%:*} sha=${entry##*:}
  f=$name.tar.xz
  if [ ! -f "$RD/$f" ]; then
    curl -sSfL -o "$RD/$f" "https://static.rust-lang.org/dist/$RUST_DIST_DATE/$f"
    curl -sSfL -o "$RD/$f.asc" "https://static.rust-lang.org/dist/$RUST_DIST_DATE/$f.asc"
  fi
  verify_sig "$RD/$f.asc" "$RD/$f" "$RUST_SIGNER_FPR"
  verify_sha "$RD/$f" "$sha"
  python3 -I - "$RD/channel-rust-$RUST_VERSION.toml" "$name" "$sha" <<'EOF' || die "channel manifest disagrees on $name"
import sys, tomllib
m = tomllib.load(open(sys.argv[1], 'rb'))
name, sha = sys.argv[2], sys.argv[3]
for pkg, p in m['pkg'].items():
    for tgt, e in p.get('target', {}).items():
        if e.get('xz_url', '').endswith('/' + name + '.tar.xz'):
            sys.exit(0 if e['xz_hash'] == sha else 1)
sys.exit(1)
EOF
done

# ---- aws-nitro-enclaves-image-format at the pinned commit
EG=$DL/git/aws-nitro-enclaves-image-format
if [ ! -d "$EG/.git" ]; then mkdir -p "$DL/git"; git clone -q "$EIF_URL" "$EG"; fi
got=$(git -C "$EG" rev-parse --verify "$EIF_COMMIT^{commit}") || die "EIF_COMMIT not in the clone"
[ "$got" = "$EIF_COMMIT" ] || die "EIF commit is $got"
LOCK=$REPO/image/eif/eif_build.Cargo.lock
verify_sha "$LOCK" "$EIF_LOCK_SHA256"

# ---- fresh build context
rm -rf "$CTX"; mkdir -p "$CTX/rust"
for entry in $RUST_COMPONENTS; do cp "$RD/${entry%%:*}.tar.xz" "$CTX/rust/"; done
git -C "$EG" archive --format=tar "$EIF_COMMIT" > "$CTX/eif-src.tar"
cp "$LOCK" "$CTX/eif_build.Cargo.lock"
cp "$HERE/Dockerfile" "$HERE/shim.sh" "$CTX/"
cp /etc/ssl/certs/ca-certificates.crt "$CTX/ca.crt"

pins=$(printf '%s' "$APT_PINS" | tr '\n' ' ')
DOCKER_BUILDKIT=1 docker build --progress=plain \
  --build-arg BASE_IMAGE="$BASE_IMAGE" --build-arg APT_SNAPSHOT="$APT_SNAPSHOT" \
  --build-arg APT_PINS="$pins" --build-arg RUST_VERSION="$RUST_VERSION" \
  --build-arg EIF_COMMIT="$EIF_COMMIT" \
  --target builder -t "$IMAGE_TAG" "$CTX"

# ---- record what was built
iid=$(docker image inspect "$IMAGE_TAG" --format '{{.Id}}')
size=$(docker image inspect "$IMAGE_TAG" --format '{{.Size}}')
docker run --rm --network none "$IMAGE_TAG" cat /etc/zdr-builder/dpkg.txt > "$AUDIT_BUILD/builder-dpkg.txt"
docker run --rm --network none "$IMAGE_TAG" cat /etc/zdr-builder/tools.txt > "$AUDIT_BUILD/builder-tools.txt"
eifsha=$(docker run --rm --network none "$IMAGE_TAG" sha384sum /opt/eif/bin/eif_build | cut -d' ' -f1)
python3 -I - "$EVID" "$AUDIT_BUILD" <<EOF
import hashlib, json, sys
out, ab = sys.argv[1], sys.argv[2]
dpkg = open(ab + '/builder-dpkg.txt').read().splitlines()
tools = open(ab + '/builder-tools.txt').read().splitlines()
pins = """$pins""".split()
have = {l.split()[0]: l.split()[1] for l in dpkg}
pin_check = {p.split('=', 1)[0]: {'pinned': p.split('=', 1)[1], 'installed': have.get(p.split('=', 1)[0])} for p in pins}
json.dump({
  'image_tag': '$IMAGE_TAG', 'image_id': '$iid', 'image_size_bytes': int('$size'),
  'base_image': '$BASE_IMAGE', 'apt_snapshot': '$APT_SNAPSHOT',
  'apt_pins_all_installed': all(v['pinned'] == v['installed'] for v in pin_check.values()),
  'apt_pins': pin_check,
  'dpkg_list_sha256': hashlib.sha256(open(ab + '/builder-dpkg.txt', 'rb').read()).hexdigest(),
  'dpkg_packages': len(dpkg),
  'rust': {'version': '$RUST_VERSION', 'dist_date': '$RUST_DIST_DATE', 'signer': '$RUST_SIGNER_FPR',
           'components': {e.split(':')[0]: e.split(':')[1] for e in """$RUST_COMPONENTS""".split()}},
  'eif_build': {'url': '$EIF_URL', 'commit': '$EIF_COMMIT', 'lock_sha256': '$EIF_LOCK_SHA256',
                'binary_sha384': '$eifsha'},
  'tools': tools,
  'dockerfile_sha256': hashlib.sha256(open('$HERE/Dockerfile', 'rb').read()).hexdigest(),
  'versions_env_sha256': hashlib.sha256(open('$HERE/versions.env', 'rb').read()).hexdigest(),
}, open(out, 'w'), indent=1, sort_keys=True)
EOF
echo "built $IMAGE_TAG ($iid, $size bytes); record: $EVID"
