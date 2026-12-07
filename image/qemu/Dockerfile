# syntax=docker/dockerfile:1
# Local AWS Nitro Enclaves stand-in: QEMU (-M nitro-enclave) and vhost-device-vsock.
# Built by image/qemu/build.sh, which verifies every input and assembles the build context:
#   qemu-${QEMU_VERSION}.tar.xz, vhost-device.tar, patches/, rust/*.tar.xz, ca.crt
# The context never holds anything unverified. ca.crt (the host CA bundle) is bind-mounted
# for apt's https transport only; apt still checks the archive signatures with the Ubuntu keyring.
ARG BASE_IMAGE
FROM ${BASE_IMAGE} AS base
ARG APT_SNAPSHOT
ENV DEBIAN_FRONTEND=noninteractive LC_ALL=C.UTF-8
RUN rm -f /etc/apt/sources.list && \
    printf 'Types: deb\nURIs: https://snapshot.ubuntu.com/ubuntu/%s\nSuites: noble noble-updates noble-security\nComponents: main universe\nSigned-By: /usr/share/keyrings/ubuntu-archive-keyring.gpg\n' \
      "${APT_SNAPSHOT}" > /etc/apt/sources.list.d/ubuntu.sources && \
    printf 'Acquire::Retries "5";\nAPT::Install-Recommends "false";\nBinary::apt::APT::Keep-Downloaded-Packages "true";\n' \
      > /etc/apt/apt.conf.d/90zdr && rm -f /etc/apt/apt.conf.d/docker-clean

# ---------------------------------------------------------------- QEMU
FROM base AS qemu-build
ARG QEMU_VERSION
RUN --mount=type=bind,source=ca.crt,target=/etc/zdr-ca.crt \
    --mount=type=cache,id=zdr-apt-cache,target=/var/cache/apt,sharing=locked \
    --mount=type=cache,id=zdr-apt-lists,target=/var/lib/apt/lists,sharing=locked \
    apt-get -o Acquire::https::CaInfo=/etc/zdr-ca.crt update && \
    apt-get -o Acquire::https::CaInfo=/etc/zdr-ca.crt install -y \
      gcc make ninja-build pkg-config python3 python3-venv xz-utils bzip2 \
      libglib2.0-dev zlib1g-dev libcbor-dev libgnutls28-dev libfdt-dev
RUN --mount=type=bind,source=qemu-${QEMU_VERSION}.tar.xz,target=/src/qemu.tar.xz \
    mkdir -p /build && tar -C /build -xf /src/qemu.tar.xz
WORKDIR /build/qemu-${QEMU_VERSION}
# Only what -M nitro-enclave needs: x86_64 system emulation with KVM, libcbor + gnutls
# (virtio-nsm, EIF loader), vhost-user (vhost-user-vsock), libfdt (microvm).
RUN ./configure --prefix=/opt/qemu --target-list=x86_64-softmmu \
      --without-default-features --enable-kvm --enable-tcg \
      --enable-libcbor --enable-gnutls --enable-vhost-user --enable-fdt=system \
      --disable-docs --disable-rust --disable-werror && \
    make -j12 && make install && \
    /opt/qemu/bin/qemu-system-x86_64 -machine help | grep -q '^nitro-enclave '

# ---------------------------------------------------------------- vhost-device-vsock
FROM base AS vsock-build
ARG RUST_VERSION
RUN --mount=type=bind,source=ca.crt,target=/etc/zdr-ca.crt \
    --mount=type=cache,id=zdr-apt-cache,target=/var/cache/apt,sharing=locked \
    --mount=type=cache,id=zdr-apt-lists,target=/var/lib/apt/lists,sharing=locked \
    apt-get -o Acquire::https::CaInfo=/etc/zdr-ca.crt update && \
    apt-get -o Acquire::https::CaInfo=/etc/zdr-ca.crt install -y gcc libc6-dev patch xz-utils ca-certificates
RUN --mount=type=bind,source=rust,target=/src/rust \
    mkdir -p /tmp/rust && cd /tmp/rust && \
    for c in rustc cargo rust-std; do \
      tar -xf /src/rust/$c-${RUST_VERSION}-x86_64-unknown-linux-gnu.tar.xz && \
      ./$c-${RUST_VERSION}-x86_64-unknown-linux-gnu/install.sh --prefix=/usr/local --disable-ldconfig > /dev/null ; \
    done && cd / && rm -rf /tmp/rust && rustc --version && cargo --version
RUN --mount=type=bind,source=vhost-device.tar,target=/src/vhost-device.tar \
    --mount=type=bind,source=patches,target=/src/patches \
    mkdir -p /build && tar -C /build -xf /src/vhost-device.tar && \
    cd /build/vhost-device && patch -p1 < /src/patches/vhost-device-vsock-parent-cid3.patch
WORKDIR /build/vhost-device
ENV CARGO_HOME=/build/cargo-home
RUN cargo build --locked --release -p vhost-device-vsock && \
    install -D -m 0755 target/release/vhost-device-vsock /opt/vhost/bin/vhost-device-vsock

# ---------------------------------------------------------------- runtime
FROM base AS runtime
RUN --mount=type=bind,source=ca.crt,target=/etc/zdr-ca.crt \
    --mount=type=cache,id=zdr-apt-cache,target=/var/cache/apt,sharing=locked \
    --mount=type=cache,id=zdr-apt-lists,target=/var/lib/apt/lists,sharing=locked \
    apt-get -o Acquire::https::CaInfo=/etc/zdr-ca.crt update && \
    apt-get -o Acquire::https::CaInfo=/etc/zdr-ca.crt install -y \
      libglib2.0-0t64 zlib1g libcbor0.10 libgnutls30t64 libfdt1
COPY --from=qemu-build /opt/qemu /opt/qemu
COPY --from=vsock-build /opt/vhost /opt/vhost
ENV PATH=/opt/qemu/bin:/opt/vhost/bin:/usr/local/sbin:/usr/local/bin:/usr/sbin:/usr/bin:/sbin:/bin
RUN qemu-system-x86_64 --version && qemu-system-x86_64 -machine help | grep '^nitro-enclave ' && \
    vhost-device-vsock --version
