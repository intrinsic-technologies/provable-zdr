# syntax=docker/dockerfile:1
# The pinned builder: the environment in which a release is rebuilt.
# Assembled by image/builder/build.sh, which verifies every input first. The build context holds:
#   ca.crt            the host CA bundle, bind-mounted for apt's https transport only (apt still
#                     checks the archive signatures with the Ubuntu keyring in the base image)
#   rust/*.tar.xz     Rust component tarballs (GPG-verified, sha256 checked against versions.env)
#   eif-src.tar       aws-nitro-enclaves-image-format at EIF_COMMIT (git archive of a verified clone)
#   eif_build.Cargo.lock
#   shim.sh           the +TOOLCHAIN shim for cargo and rustc
# Nothing from the audited repository is in the image except the eif_build lockfile.
ARG BASE_IMAGE
FROM ${BASE_IMAGE} AS base
ARG APT_SNAPSHOT
ARG APT_PINS
ENV DEBIAN_FRONTEND=noninteractive LC_ALL=C.UTF-8 TZ=UTC
RUN rm -f /etc/apt/sources.list /etc/apt/sources.list.d/* && \
    printf 'Types: deb\nURIs: https://snapshot.ubuntu.com/ubuntu/%s\nSuites: noble noble-updates noble-security\nComponents: main universe\nSigned-By: /usr/share/keyrings/ubuntu-archive-keyring.gpg\n' \
      "${APT_SNAPSHOT}" > /etc/apt/sources.list.d/ubuntu.sources && \
    printf 'Acquire::Retries "5";\nAPT::Install-Recommends "false";\n' > /etc/apt/apt.conf.d/90zdr
RUN --mount=type=bind,source=ca.crt,target=/etc/zdr-ca.crt \
    --mount=type=cache,id=zdr-audit-apt-cache,target=/var/cache/apt,sharing=locked \
    --mount=type=cache,id=zdr-audit-apt-lists,target=/var/lib/apt/lists,sharing=locked \
    apt-get -o Acquire::https::CaInfo=/etc/zdr-ca.crt update && \
    apt-get -o Acquire::https::CaInfo=/etc/zdr-ca.crt install -y ${APT_PINS} && \
    mkdir -p /etc/zdr-builder && \
    dpkg-query -W -f '${Package} ${Version} ${Architecture}\n' | LC_ALL=C sort > /etc/zdr-builder/dpkg.txt

# ---------------------------------------------------------------- Rust 1.98.1
FROM base AS toolchain
ARG RUST_VERSION
RUN --mount=type=bind,source=rust,target=/src/rust \
    mkdir -p /tmp/rust && cd /tmp/rust && \
    for t in /src/rust/*.tar.xz; do \
      tar -xf "$t" && d=$(basename "$t" .tar.xz) && \
      ./"$d"/install.sh --prefix=/opt/rust --disable-ldconfig > /dev/null && rm -rf "$d" || exit 1; \
    done && cd / && rm -rf /tmp/rust
# The repository's scripts call `cargo +1.98.1` and `rustc +1.98.1` (rustup syntax). The shim accepts
# exactly that toolchain name and refuses any other, so a script cannot silently use another Rust.
RUN --mount=type=bind,source=shim.sh,target=/src/shim.sh \
    for t in cargo rustc; do sed "s/@TOOL@/$t/; s/@VERSION@/${RUST_VERSION}/" /src/shim.sh > /usr/local/bin/$t && \
      chmod 0755 /usr/local/bin/$t; done && \
    rustc +${RUST_VERSION} -Vv && cargo --version && \
    ls /opt/rust/lib/rustlib/ && \
    test -d /opt/rust/lib/rustlib/x86_64-unknown-none && test -d /opt/rust/lib/rustlib/x86_64-unknown-linux-musl
ENV PATH=/usr/local/bin:/opt/rust/bin:/usr/sbin:/usr/bin:/sbin:/bin

# ---------------------------------------------------------------- eif_build at the pinned commit
FROM toolchain AS eif
ARG EIF_COMMIT
RUN --mount=type=bind,source=eif-src.tar,target=/src/eif-src.tar \
    --mount=type=bind,source=eif_build.Cargo.lock,target=/src/Cargo.lock \
    mkdir -p /build/eif && tar -C /build/eif -xf /src/eif-src.tar && cp /src/Cargo.lock /build/eif/Cargo.lock
WORKDIR /build/eif
# Network is used here only to fetch the crates named in the lockfile; cargo checks each crate's
# sha256 against the lockfile (--locked).
RUN CARGO_HOME=/build/cargo-home cargo build --locked --release -p eif_build && \
    install -D -m 0755 target/release/eif_build /opt/eif/bin/eif_build && \
    printf '%s\n' "${EIF_COMMIT}" > /opt/eif/COMMIT && \
    rm -rf /build/cargo-home target

# ---------------------------------------------------------------- final image
FROM toolchain AS builder
COPY --from=eif /opt/eif /opt/eif
ENV PATH=/usr/local/bin:/opt/rust/bin:/opt/eif/bin:/usr/sbin:/usr/bin:/sbin:/bin \
    EIF_BUILD=/opt/eif/bin/eif_build
RUN gcc --version | head -1 && ld --version | head -1 && python3 --version && \
    eif_build --help > /dev/null && \
    { rustc -Vv; gcc --version | head -1; ld --version | head -1; gzip --version | head -1; \
      python3 --version; make --version | head -1; cat /opt/eif/COMMIT; } > /etc/zdr-builder/tools.txt
