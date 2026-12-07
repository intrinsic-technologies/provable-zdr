#!/usr/bin/env bash
set -euo pipefail
gateway=$(cd "$(dirname "$0")" && pwd)
out=$(mkdir -p "${1:-$gateway/../build/gate}" && cd "${1:-$gateway/../build/gate}" && pwd)
mode=${2:-release}
case "$mode" in release|test-hooks|qemu-short) ;; *) exit 2;; esac
scratch=$(mktemp -d "$out/build.XXXXXXXX")
trap 'rm -rf "$scratch"' EXIT
export TMPDIR="$scratch" CARGO_BUILD_JOBS=4
unset CARGO_ENCODED_RUSTFLAGS
build() {
    local d="$scratch/$1"
    mkdir -p "$d"
    if [[ "$mode" != release && -n "${ZDR_GATE_IMAGES:-}" ]]; then
        ln -s "$(cd "$ZDR_GATE_IMAGES" && pwd)" "$d/images"
    else
        python3 "$gateway/tools/gate-images.py" "$d/images"
    fi
    cmp "$gateway/crypto/images.json" "$d/images/crypto-images.json"
    local args=()
    if [[ "$mode" != release ]]; then args+=(--features "$mode"); fi
    ( cd "$gateway/crates/zdr-gate"
      export ZDR_GATE_IMAGES="$d/images"
      local flags=(-C target-cpu=x86-64 -C relocation-model=static -C linker=ld
                   -C "link-arg=-L$d/images" -C "link-arg=-T$PWD/layout.ld" -C "link-arg=$d/images/images.o"
                   "--remap-path-prefix=$PWD=/gate" "--remap-path-prefix=$gateway=/gateway")
      printf -v CARGO_ENCODED_RUSTFLAGS '%s\x1f' "${flags[@]}"
      export CARGO_ENCODED_RUSTFLAGS=${CARGO_ENCODED_RUSTFLAGS%$'\x1f'}
      cargo build --locked -j 4 --release --target x86_64-unknown-none --target-dir "$d/target" "${args[@]}"
    )
    cp "$d/target/x86_64-unknown-none/release/zdr-gate" "$d/init"
    python3 "$gateway/tools/check-gate.py" "$d/init" "$d/images/crypto-images.json" "$mode"
}
build a
if [[ "$mode" == release ]]; then
    build b
    cmp "$scratch/a/init" "$scratch/b/init"
    python3 "$gateway/tools/gate-census.py" "$scratch/a/init"
fi
mv -f "$scratch/a/init" "$out/zdr-gate-$mode"
(cd "$out" && sha256sum "zdr-gate-$mode" | tee "zdr-gate-$mode.sha256")
