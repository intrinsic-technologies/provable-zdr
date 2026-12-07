#!/bin/sh
# zdr-audit builder shim for @TOOL@: the image has exactly one Rust toolchain, @VERSION@, in /opt/rust.
# A leading "+@VERSION@" (rustup syntax, used by the repository's build scripts) is accepted and
# dropped; any other "+toolchain" is refused, so a script cannot silently build with another Rust.
case "${1:-}" in
  +@VERSION@) shift ;;
  +*) echo "zdr-audit builder: only Rust @VERSION@ is installed; refusing '$1'" >&2; exit 2 ;;
esac
exec /opt/rust/bin/@TOOL@ "$@"
