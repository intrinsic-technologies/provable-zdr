#!/usr/bin/env bash
# The zdr-client release binary, built reproducibly:
#
#   client/build-release.sh [--features LIST] [--commit REV] [--out DIR] [--jobs N] [--install] [--evidence]
#
#   --features  cargo features (default: none = the release binary). dev-unsigned (QEMU documents) and test-hooks
#               (the test CA root in place of AWS Nitro Root-G1, small seal-weights chunks) are TEST builds,
#               never a release; they use the same recipe so that tests run reproducible bytes
#   --commit    build `git archive REV -- client` instead of the working tree's client/ (tracked and untracked,
#               not ignored, files: git ls-files -co --exclude-standard)
#   --out       the run directory (default $ZDR_BUILD/client-release/<label>-<UTC time>; must not exist)
#   --jobs      cargo -j and docker --cpus (default 8, at most 8)
#   --install   copy the binary to build/client/zdr-client (release) or build/client/zdr-client-<features>
#   --evidence  also record the build in build/client/build.json (the entry for this feature set is
#               replaced; the others are kept). Without it the record is only OUT/build.json
#
# Two builds, a and b, each from its own copy of the source, its own CARGO_HOME (filled with network by
# `cargo fetch --locked`: cargo checks every crate against Cargo.lock's checksum) and its own target directory,
# then `cargo build --release --locked --offline --bin zdr-client` with no network, in the pinned builder
# zdr-audit-builder:r1 (Rust 1.98.1, image/builder/). Inside the container the paths are fixed: /build/client,
# /build/cargo-home, /build/target, /build/home, and RUSTFLAGS remaps them and the sysroot:
#   --remap-path-prefix=/build/client=/client --remap-path-prefix=/build/cargo-home/registry/src=/registry
#   --remap-path-prefix=/opt/rust=/rustc
# The release digest is the sha256 and sha384 of build a's target/release/zdr-client, and it exists only if a and
# b are byte-identical; otherwise the script exits 1. The record also has the tree digest of the client source
# and the path strings found in the binary.
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
REPO=$(cd "$HERE/.." && pwd)
ZDR_BUILD=${ZDR_BUILD:-$(cd "$(dirname "$0")/.." && pwd)/build}
IMAGE_TAG=zdr-audit-builder:r1
FEATURES= REV= OUT= JOBS=8 INSTALL=0 EVIDENCE=0
while [ $# -gt 0 ]; do
  case "$1" in
    --features) FEATURES=$2; shift 2 ;;
    --commit) REV=$2; shift 2 ;;
    --out) OUT=$2; shift 2 ;;
    --jobs) JOBS=$2; shift 2 ;;
    --install) INSTALL=1; shift ;;
    --evidence) EVIDENCE=1; shift ;;
    -h|--help) sed -n '2,29p' "$0"; exit 0 ;;
    *) echo "unknown option $1" >&2; exit 2 ;;
  esac
done
[[ "$JOBS" =~ ^[1-8]$ ]] || { echo "--jobs must be 1..8" >&2; exit 2; }
case "$FEATURES" in ''|dev-unsigned|test-hooks) ;; *) echo "--features: '' (release), dev-unsigned or test-hooks" >&2; exit 2 ;; esac
LABEL=${FEATURES:-release}
OUT=${OUT:-$ZDR_BUILD/client-release/$LABEL-$(date -u +%Y%m%dT%H%M%SZ)}
[ -e "$OUT" ] && { echo "$OUT exists" >&2; exit 2; }
mkdir -p "$OUT"
OUT=$(cd "$OUT" && pwd)
IMAGE_ID=$(docker image inspect "$IMAGE_TAG" --format '{{.Id}}')
log() { printf '[client/build-release %s] %s\n' "$(date -u +%H:%M:%S)" "$*"; }

# The source, once: OUT/source/client. Every build copies it.
mkdir -p "$OUT/source"
if [ -n "$REV" ]; then
  COMMIT=$(git -C "$REPO" rev-parse "$REV^{commit}")
  git -C "$REPO" archive "$COMMIT" client | tar -x -C "$OUT/source"
  SRC_KIND="git archive $COMMIT -- client"
else
  COMMIT=$(git -C "$REPO" rev-parse HEAD)
  (cd "$REPO" && git ls-files -co --exclude-standard -z client | tar --null -T - -cf -) | tar -x -C "$OUT/source"
  if git -C "$REPO" diff --quiet HEAD -- client && [ -z "$(git -C "$REPO" ls-files -o --exclude-standard client)" ]; then
    SRC_KIND="working tree, equal to HEAD $COMMIT"
  else
    SRC_KIND="working tree (differs from HEAD $COMMIT: $(git -C "$REPO" status --porcelain -- client | tr '\n' ';'))"
  fi
fi
[ -f "$OUT/source/client/Cargo.lock" ] || { echo "no client/Cargo.lock in the source" >&2; exit 1; }
SRC_DIGEST=$(cd "$OUT/source" && find client -type f -print0 | LC_ALL=C sort -z | xargs -0 sha384sum | sha384sum | cut -d' ' -f1)

FLAGS="--remap-path-prefix=/build/client=/client --remap-path-prefix=/build/cargo-home/registry/src=/registry --remap-path-prefix=/opt/rust=/rustc"
build() { # $1 = a | b
  local h=$OUT/$1
  mkdir -p "$h/cargo-home" "$h/target" "$h/home"
  cp -a "$OUT/source/client" "$h/client"
  local common=(--rm --user "$(id -u):$(id -g)" --cpus "$JOBS" -e HOME=/build/home -e TZ=UTC
                -e CARGO_HOME=/build/cargo-home -e CARGO_TARGET_DIR=/build/target
                -v "$h/client:/build/client" -v "$h/cargo-home:/build/cargo-home" -v "$h/target:/build/target"
                -v "$h/home:/build/home" -w /build/client)
  log "build $1: cargo fetch --locked (network)"
  docker run --name "zdr-client-release-$1-$$" "${common[@]}" "$IMAGE_TAG" cargo fetch --locked > "$h/fetch.log" 2>&1
  log "build $1: cargo build --release --locked --offline${FEATURES:+ --features $FEATURES} (no network)"
  docker run --name "zdr-client-release-$1-$$" "${common[@]}" --network none -e RUSTFLAGS="$FLAGS" -e CARGO_NET_OFFLINE=true \
    "$IMAGE_TAG" bash -c "rustc -Vv > /build/target/rustc-vv.txt && cargo -V > /build/target/cargo-v.txt && \
      cargo build --release --locked --offline -j $JOBS --bin zdr-client ${FEATURES:+--features $FEATURES}" > "$h/build.log" 2>&1 ||
    { tail -20 "$h/build.log" >&2; exit 1; }
}
build a
build b

python3 -I - "$OUT" "$REPO" "$IMAGE_TAG" "$IMAGE_ID" "$FEATURES" "$LABEL" "$SRC_KIND" "$SRC_DIGEST" "$FLAGS" "$JOBS" "$EVIDENCE" <<'EOF'
import hashlib, json, os, sys, time
out, repo, tag, iid, features, label, src_kind, src_digest, flags, jobs, evidence = sys.argv[1:]
builds = {}
for n in ('a', 'b'):
    b = open(f'{out}/{n}/target/release/zdr-client', 'rb').read()
    needles = ['/build/', '/home/', '/mnt/', out, repo]
    builds[n] = {'host_dir': f'{out}/{n}', 'bytes': len(b), 'sha256': hashlib.sha256(b).hexdigest(),
                 'sha384': hashlib.sha384(b).hexdigest(), 'path_strings': {s: b.count(s.encode()) for s in needles},
                 'rustc': open(f'{out}/{n}/target/rustc-vv.txt').read().splitlines(),
                 'cargo': open(f'{out}/{n}/target/cargo-v.txt').read().strip()}
same = builds['a']['sha256'] == builds['b']['sha256']
rec = {'tool': 'client/build-release.sh', 'label': label, 'features': features.split(',') if features else [],
       'role': 'release' if not features else 'TEST ONLY (never a release): ' + features,
       'when_utc': time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime()),
       'source': src_kind, 'client_source_tree_sha384': src_digest,
       'builder_image': tag, 'builder_image_id': iid,
       'container_paths': {'source': '/build/client', 'cargo_home': '/build/cargo-home', 'target': '/build/target'},
       'rustflags': flags, 'jobs': int(jobs),
       'command': 'cargo build --release --locked --offline --bin zdr-client' + (f' --features {features}' if features else ''),
       'cargo_lock_sha256': hashlib.sha256(open(f'{out}/source/client/Cargo.lock', 'rb').read()).hexdigest(),
       'builds': builds, 'a_equals_b': same,
       'sha256': builds['a']['sha256'] if same else None, 'sha384': builds['a']['sha384'] if same else None,
       'bytes': builds['a']['bytes'] if same else None}
json.dump(rec, open(f'{out}/build.json', 'w'), indent=1, sort_keys=True)
if evidence == '1' and same:
    p = os.path.join(repo, 'build', 'client', 'build.json')
    try:
        cur = json.load(open(p))
    except (OSError, ValueError):
        cur = {}
    if cur.get('tool') != 'client/build-release.sh':
        cur = {}
    cur.update({'tool': 'client/build-release.sh',
                'what': 'zdr-client built reproducibly (two builds byte-identical) in zdr-audit-builder:r1; the release '
                        'digest is builds.release.sha384. dev-unsigned and test-hooks are TEST builds made the same way.'})
    rows = {k: v for k, v in cur.get('builds', {}).items() if k != label}
    rows[label] = {k: v for k, v in rec.items() if k != 'tool'}
    for v in rows.values():
        for n in v.get('builds', {}).values():
            n.pop('host_dir', None)
    cur['builds'] = dict(sorted(rows.items()))
    os.makedirs(os.path.dirname(p), exist_ok=True)
    json.dump(cur, open(p, 'w'), indent=1, sort_keys=True)
    open(p, 'a').write('\n')
print(json.dumps({'label': label, 'a_equals_b': same, 'sha256': rec['sha256'], 'sha384': rec['sha384'],
                  'client_source_tree_sha384': src_digest}, indent=1))
sys.exit(0 if same else 1)
EOF
if [ "$INSTALL" = 1 ]; then
  mkdir -p "$REPO/build/client"
  dst=$REPO/build/client/zdr-client${FEATURES:+-$FEATURES}
  cp "$OUT/a/target/release/zdr-client" "$dst.tmp" && mv "$dst.tmp" "$dst"
  log "installed $dst"
fi
log "record: $OUT/build.json"
