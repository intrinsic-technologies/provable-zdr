#!/usr/bin/env bash
set -euo pipefail
export SOURCE_DATE_EPOCH=0
cd /src
sha256sum --check --strict <<'HASHES'
d585fd3b613c66151fc3249e8ed44f77020cb5e6c1e635a616d3f9f82460512a  musl-1.2.6.tar.gz
ba9cc681afca79f994f815dfeffc4a61c5b3ca8c5d4d4dcb75c8d375856ba548  llama2.c/runq.c
HASHES

# The source path, prefix, configure options and default musl CFLAGS are fixed: the proofs are about the bytes they give.
mkdir /build/musl-src /build/musl
tar -xzf musl-1.2.6.tar.gz -C /build/musl-src --strip-components=1
cd /build/musl
/build/musl-src/configure --disable-shared --prefix=/build/musl/prefix >/dev/null
make -s -j"$JOBS" install >/dev/null

flags=(-O3 -static -no-pie -fno-pie -ffp-contract=off)
cc=/build/musl/prefix/bin/musl-gcc
"$cc" "${flags[@]}" -c /src/llama2.c/runq.c -o /out/runq.o
"$cc" "${flags[@]}" -Wl,-t /out/runq.o -o /out/runq -lm > /build/link-inputs
"$cc" "${flags[@]}" -g /src/llama2.c/runq.c -o /out/runq.debug -lm
cp prefix/lib/libc.a /out/  # input to the census' symbol attribution
{
  sed -n 's/^FROM /base: /p' /recipe/Dockerfile
  echo "debian snapshot: $DEBIAN_SNAPSHOT"
  dpkg-query -W gcc gcc-14-x86-64-linux-gnu binutils libc6-dev make
  echo "musl: 1.2.6 --disable-shared --prefix=/build/musl/prefix"
  echo "runq.c: llama2.c 350e04fe35433e6d2941dce5a1f53308f87058eb"
  echo "flags: ${flags[*]} -lm"
  sha256sum /src/musl-1.2.6.tar.gz /src/llama2.c/runq.c /recipe/{Dockerfile,build.sh,build-in-container.sh}
  sha256sum "$(command -v gcc)" "$(gcc -print-prog-name=cc1)" "$(command -v ld)"
  sha256sum prefix/lib/{crt1.o,Scrt1.o,rcrt1.o,crti.o,crtn.o,musl-gcc.specs}
  sort -u /build/link-inputs | while read -r input; do sha256sum "$(realpath "$input")"; done
  (cd /out && sha256sum libc.a runq.o runq runq.debug)
} >/out/build-info.txt
