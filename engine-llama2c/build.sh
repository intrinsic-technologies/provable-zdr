#!/usr/bin/env bash
# Build unmodified runq.c against a freshly compiled musl in a networkless container.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mkdir -p "${1:-$here/../build/llama2c}" && cd "${1:-$here/../build/llama2c}" && pwd)
work=$(mktemp -d "$out/.llama2c-build.XXXXXX")
trap 'rm -rf "$work"' EXIT
archive=${MUSL_TARBALL:-$work/musl-1.2.6.tar.gz}
if [[ -z ${MUSL_TARBALL:-} ]]; then
  curl_opts=(--fail --silent --show-error --location --connect-timeout 8 --max-time 90)
  curl "${curl_opts[@]}" -o "$archive" https://musl.libc.org/releases/musl-1.2.6.tar.gz ||
    curl "${curl_opts[@]}" -o "$archive" https://sources.buildroot.net/musl/musl-1.2.6.tar.gz
fi
archive=$(realpath "$archive")
tar -C "$here" -cf - Dockerfile build.sh build-in-container.sh |
  docker build --platform linux/amd64 --iidfile "$work/image" - >&2
mkdir "$work/out"
docker run --rm --network none --platform linux/amd64 --user "$(id -u):$(id -g)" \
  --tmpfs /build:exec,mode=1777 --env JOBS="${JOBS:-4}" \
  -v "$archive:/src/musl-1.2.6.tar.gz:ro" \
  -v "$here/../third_party/llama2.c:/src/llama2.c:ro" -v "$work/out:/out" \
  "$(cat "$work/image")"
mv "$work/out/"* "$out/"
cat "$out/build-info.txt"
