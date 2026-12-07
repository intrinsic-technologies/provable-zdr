# The amd64 toolchain that builds musl and runq.
FROM debian@sha256:a72b4433de1cf7d6bae0c4cee74d0547f58601a643b3375f070c51600d63b6b2
ENV DEBIAN_SNAPSHOT=20261101T000000Z LC_ALL=C TZ=UTC
RUN rm -f /etc/apt/sources.list.d/debian.sources \
 && echo "deb [check-valid-until=no] http://snapshot.debian.org/archive/debian/${DEBIAN_SNAPSHOT} trixie main" >/etc/apt/sources.list \
 && nice -n 10 apt-get update -qq \
 && DEBIAN_FRONTEND=noninteractive nice -n 10 apt-get install -qy --no-install-recommends \
      gcc=4:14.2.0-1 gcc-14=14.2.0-19 gcc-14-x86-64-linux-gnu=14.2.0-19 \
      binutils=2.44-3 libc6-dev=2.41-12+deb13u4 make=4.4.1-2 \
 && rm -rf /var/lib/apt/lists/*
COPY Dockerfile build.sh build-in-container.sh /recipe/
ENTRYPOINT ["nice", "-n", "10", "bash", "/recipe/build-in-container.sh"]
