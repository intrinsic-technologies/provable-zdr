#!/usr/bin/env bash
# proofs/build.sh: build the proofs and check the gate's two theorems, with Lean alone.
#
#   proofs/build.sh [--threads N] [--lake-cache DIR | --shared-lake-cache]
#
#   --threads   LEAN_NUM_THREADS (default 12, at most 64)
#   --lake-cache DIR     reuse DIR as Lake's artefact cache (LAKE_CACHE_DIR); it is created if missing
#   --shared-lake-cache  Lake's own default, the toolchain-wide cache that every build on the host shares
#
# It needs elan with the toolchain named in lean-toolchain, and nothing else: no other tool generates
# or checks anything here. The Lean files generated from the binaries are checked in; Lean checks
# them against the bytes of program/*.elf, which the statements embed.
#
# By default Lake's artefact cache is a new, empty directory of this run
# (build-logs/lake-cache/<UTC time>-<pid>), so every module is compiled from source.
#
# Steps; the script exits non-zero at the first failure:
#  1. `lake env true`: Lake clones the four pinned packages of lake-manifest.json if .lake/packages
#     does not hold them. Nothing is updated: the manifest must stay unchanged. This is the only step
#     that may use the network.
#  2. The generated files: `sha256sum -c generated.sha256`, and the files that start with the
#     generated-file line are exactly the Lean files of that list.
#  3. `lake build ProvableZdr` and the two theorem modules: the root ProvableZdr.lean imports the
#     gate statements (ProvableZdr.Spec.Gate.Statements) and the modules that prove them
#     (ProvableZdr.Gate.Proof.Skeleton.ZdrInstance and ...FaithfulInstance).
#  4. The leaf audit: `lake build ProvableZdr.Gate.Proof.Skeleton.InstanceAudit`, a module nothing
#     imports, walks the constants both theorems reach and prints
#     `LEAVES <zdr>,<faithful> N | axioms [...] | visited K`: N must be 0 and the axioms exactly
#     Classical.choice, Quot.sound and propext. Self-test: on a file outside the source tree, the same
#     command must report the open leaf of a throwaway theorem proved by `sorry`, through a second
#     theorem that uses it, and none for a closed one.
#  5. The gate-wide axiom check: `lake env lean tools/CheckAxiomsGate.lean` walks every constant of
#     every module under ProvableZdr.Gate, P256, Hkdf, AesGcm, Crypto and Standards in the two
#     theorems' import closure and prints `GATE-AXIOMS checked=N bad=K`: K must be 0. Self-test first:
#     the same file with one theorem proved by `sorry` added must report that theorem, and only it.
#  6. `#print axioms` of ProvableZdr.Gate.Proof.ZdrInstance.zdr and
#     ProvableZdr.Gate.Proof.FaithfulInstance.faithful must show exactly propext, Classical.choice
#     and Quot.sound.
#  7. The tests of the statements: `lake build` of the Spec test modules (ProvableZdr.Spec.Gate.*Tests,
#     ProvableZdr.Spec.Llama2c.Tests and StatementTests), examples that Lean's kernel checks.
# check-statements.sh, a separate script, then compares the theorems' statements with the challenge
# files in check/ and replays the proofs with Lean's kernel.
# Logs: build-logs/build-*.log.
set -euo pipefail
PROOFS=$(cd "$(dirname "$0")" && pwd)
THREADS=${LEAN_NUM_THREADS:-12} LAKE_CACHE= SHARED_CACHE=0
while [ $# -gt 0 ]; do
  case "$1" in
    --threads) THREADS=$2; shift 2 ;;
    --lake-cache) LAKE_CACHE=$2; shift 2 ;;
    --shared-lake-cache) SHARED_CACHE=1; shift ;;
    -h|--help) sed -n '2,41p' "$0"; exit 0 ;;
    *) echo "build.sh: unknown option $1" >&2; exit 2 ;;
  esac
done
[[ "$THREADS" =~ ^[0-9]+$ ]] && [ "$THREADS" -ge 1 ] && [ "$THREADS" -le 64 ] ||
  { echo "build.sh: --threads must be 1..64" >&2; exit 2; }
export LEAN_NUM_THREADS=$THREADS
LOGS=$PROOFS/build-logs
mkdir -p "$LOGS"
TOP_MODULES=(ProvableZdr.Gate.Proof.Skeleton.ZdrInstance ProvableZdr.Gate.Proof.Skeleton.FaithfulInstance)
TOP_THEOREMS=(ProvableZdr.Gate.Proof.ZdrInstance.zdr ProvableZdr.Gate.Proof.FaithfulInstance.faithful)
AUDIT_MODULE=ProvableZdr.Gate.Proof.Skeleton.InstanceAudit
SPEC_TESTS=(ProvableZdr.Spec.Gate.BootTests ProvableZdr.Spec.Gate.HpkeTests ProvableZdr.Spec.Gate.LoaderDeathTests
  ProvableZdr.Spec.Gate.SessionTests ProvableZdr.Spec.Llama2c.Tests ProvableZdr.Spec.Llama2c.StatementTests)
GENERATED_LINE='/- Generated Lean; do not edit by hand. -/'
WANT_AXIOMS=Classical.choice,Quot.sound,propext

# One build at a time in this package, where flock is installed.
if command -v flock >/dev/null; then
  exec 9> "$LOGS/build.lock"
  flock -n 9 || { echo "build.sh: another build holds $LOGS/build.lock" >&2; exit 1; }
fi

# The Lake artefact cache.
[ -n "$LAKE_CACHE" ] && [ "$SHARED_CACHE" = 1 ] && { echo "build.sh: --lake-cache and --shared-lake-cache exclude each other" >&2; exit 2; }
if [ "$SHARED_CACHE" = 0 ]; then
  if [ -z "$LAKE_CACHE" ]; then
    LAKE_CACHE=$LOGS/lake-cache/$(date -u +%Y%m%dT%H%M%SZ)-$$
    mkdir -p "$LAKE_CACHE"
    [ -z "$(ls -A "$LAKE_CACHE")" ] || { echo "build.sh: $LAKE_CACHE is not empty" >&2; exit 1; }
    CACHE_MODE="fresh (empty at start)"
  else
    mkdir -p "$LAKE_CACHE"
    CACHE_MODE="reused (--lake-cache)"
  fi
  LAKE_CACHE=$(cd "$LAKE_CACHE" && pwd)
  export LAKE_CACHE_DIR=$LAKE_CACHE LAKE_ARTIFACT_CACHE=false LAKE_NO_CACHE=true LAKE_CONFIG=
else
  CACHE_MODE="shared (Lake's default, --shared-lake-cache)"
fi

T_START=$(date +%s)
log() { printf '[build.sh %s +%ds] %s\n' "$(date -u +%H:%M:%S)" "$(( $(date +%s) - T_START ))" "$*"; }
fail() { log "FAILED: $*"; exit 1; }
# run NAME CMD...: run CMD in proofs/, output to build-logs/build-NAME.log (tail shown on failure).
run() {
  local name=$1; shift
  local out=$LOGS/build-$name.log t0
  t0=$(date +%s)
  log "$name: $*"
  if ! (cd "$PROOFS" && "$@") > "$out" 2>&1; then
    tail -n 40 "$out" >&2
    fail "$name (log: $out)"
  fi
  log "$name: done in $(( $(date +%s) - t0 ))s"
}
# flat FILE: the file on one line, runs of blanks squeezed (Lean wraps a long list over several lines).
flat() { tr '\n\t' '  ' < "$1" | tr -s ' '; }
# axiom_set "a, b, c": the names sorted and joined by commas.
axiom_set() { printf '%s' "$1" | tr ',' '\n' | sed 's/^ *//; s/ *$//; /^$/d' | LC_ALL=C sort -u | paste -sd, -; }
# re NAME: NAME as a regular expression (its dots escaped).
re() { printf '%s' "${1//./\\.}"; }

cd "$PROOFS"
log "Lake artefact cache: $CACHE_MODE${LAKE_CACHE:+: $LAKE_CACHE} ($(find "${LAKE_CACHE:-/nonexistent}" -type f 2>/dev/null | wc -l) files); LEAN_NUM_THREADS=$THREADS"
TMP=$(mktemp -d "$LOGS/build.XXXXXX")
trap 'rm -rf "$TMP"' EXIT
cp lake-manifest.json "$TMP/lake-manifest.json"

# 1. The pinned packages.
run deps lake env true
cmp -s "$TMP/lake-manifest.json" lake-manifest.json || fail "lake changed lake-manifest.json"

# 2. The generated files are the ones generated.sha256 lists, unchanged.
run generated sha256sum --check --quiet --strict generated.sha256
LISTED=$(sed -E 's/^[0-9a-f]{64}  //' generated.sha256 | grep '\.lean$' | LC_ALL=C sort || true)
FIRST=${LISTED%%$'\n'*}
if [ -n "$FIRST" ] && [ "$(head -n 1 "$FIRST")" = "$GENERATED_LINE" ]; then
  FOUND=$(grep -rlxF --include='*.lean' -e "$GENERATED_LINE" ProvableZdr AesGcm P256 Hkdf Crypto Standards | LC_ALL=C sort || true)
  [ "$LISTED" = "$FOUND" ] || fail "generated: the files with the generated-file line are not the Lean files of generated.sha256"
fi
log "generated: $(wc -l < generated.sha256) files match generated.sha256"

# 3. The statements and the two theorems.
run lake-build lake build ProvableZdr "${TOP_MODULES[@]}"

# 4. The leaf audit: the module's one walk over both theorems, then the self-test.
run leaf-audit lake build "$AUDIT_MODULE"
ROOTS=$(IFS=,; printf '%s' "${TOP_THEOREMS[*]}")
grep -q 'error:' "$LOGS/build-leaf-audit.log" && fail "leaf audit: lake reported an error (log: $LOGS/build-leaf-audit.log)"
LINE=$(flat "$LOGS/build-leaf-audit.log" | grep -oE "LEAVES $(re "$ROOTS") [0-9]+ \| axioms \[[^]]*\] \| visited [0-9]+" || true)
[ "$(printf '%s\n' "$LINE" | grep -c 'LEAVES')" = 1 ] || fail "leaf audit: expected one LEAVES line for $ROOTS (log: $LOGS/build-leaf-audit.log)"
LEAVES=$(printf '%s' "$LINE" | sed -E 's/^LEAVES [^ ]+ ([0-9]+) .*$/\1/')
AXIOMS=$(axiom_set "$(printf '%s' "$LINE" | sed -E 's/^.*axioms \[([^]]*)\].*$/\1/')")
VISITED=$(printf '%s' "$LINE" | sed -E 's/^.* visited ([0-9]+)$/\1/')
log "leaf audit: $LEAVES leaves, axioms [$AXIOMS], $VISITED constants visited"
[ "$LEAVES" = 0 ] && [ "$AXIOMS" = "$WANT_AXIOMS" ] || fail "leaf audit: expected 0 leaves and exactly [$WANT_AXIOMS]"
{
  echo "import $AUDIT_MODULE"
  echo
  echo "theorem gateLeafSelfTest0 : True := sorry"
  echo "theorem gateLeafSelfTest1 : True := gateLeafSelfTest0"
  echo "theorem gateLeafSelfTest2 : True := trivial"
  echo
  echo "#gate_leaves gateLeafSelfTest1"
  echo "#gate_leaves gateLeafSelfTest2"
  echo "#gate_leaves gateLeafSelfTest2 gateLeafSelfTest1"
} > "$TMP/GateLeafSelfTest.lean"
run leaf-selftest lake env lean "$TMP/GateLeafSelfTest.lean"
SELF=$(flat "$LOGS/build-leaf-selftest.log")
grep -q ': error' "$LOGS/build-leaf-selftest.log" && fail "leaf self-test: lean reported an error (log: $LOGS/build-leaf-selftest.log)"
[ "$(printf '%s' "$SELF" | grep -oE 'LEAVES [^ ]+ [0-9]+ \|' | wc -l)" = 3 ] || fail "leaf self-test: expected three LEAVES lines (log: $LOGS/build-leaf-selftest.log)"
printf '%s' "$SELF" | grep -qE 'LEAVES gateLeafSelfTest1 1 \| axioms \[[^]]*\] \| visited [0-9]+ gateLeafSelfTest0( |$)' ||
  fail "leaf self-test: the open leaf of gateLeafSelfTest1 was not reported"
printf '%s' "$SELF" | grep -qE 'LEAVES gateLeafSelfTest2 0 \| axioms \[[^]]*\] \| visited [0-9]+' ||
  fail "leaf self-test: the closed theorem gateLeafSelfTest2 was not reported as closed"
printf '%s' "$SELF" | grep -qE 'LEAVES gateLeafSelfTest2,gateLeafSelfTest1 1 \| axioms \[[^]]*\] \| visited [0-9]+ gateLeafSelfTest0( |$)' ||
  fail "leaf self-test: the open leaf was not reported for the pair"
log "leaf self-test: the open leaf was reported, and none for the closed theorem"

# 5. The gate-wide axiom check: the self-test, then tools/CheckAxiomsGate.lean.
AXCHECK=tools/CheckAxiomsGate.lean
[ -f "$PROOFS/$AXCHECK" ] || fail "missing proofs/$AXCHECK"
grep -q '^#eval GateTrustCheck.checkEnv$' "$PROOFS/$AXCHECK" || fail "$AXCHECK: no '#eval GateTrustCheck.checkEnv' line"
mkdir -p "$TMP/axself/ProvableZdr/Gate"
sed 's/^#eval GateTrustCheck.checkEnv$/theorem gateAxiomSelfTest : True := sorry\n\n&/' "$PROOFS/$AXCHECK" \
  > "$TMP/axself/ProvableZdr/Gate/AxiomSelfTest.lean"
log "axioms-gate-selftest: lake env lean --root=$TMP/axself (a sorry theorem; must be reported)"
t0=$(date +%s)
if lake env lean --root="$TMP/axself" "$TMP/axself/ProvableZdr/Gate/AxiomSelfTest.lean" \
    > "$LOGS/build-axioms-gate-selftest.log" 2>&1; then
  fail "axioms-gate-selftest: the checker accepted a sorry theorem (log: $LOGS/build-axioms-gate-selftest.log)"
fi
SELF=$(flat "$LOGS/build-axioms-gate-selftest.log")
BAD=$(printf '%s' "$SELF" | grep -oE 'GATE-AXIOMS-BAD [^ ]+ \([^)]*\): \[[^]]*\]' || true)
SUMM=$(printf '%s' "$SELF" | grep -oE 'GATE-AXIOMS checked=[0-9]+ bad=[0-9]+' || true)
[ "$BAD" = 'GATE-AXIOMS-BAD gateAxiomSelfTest (ProvableZdr.Gate.AxiomSelfTest): [sorryAx]' ] && [ "${SUMM##*bad=}" = 1 ] ||
  fail "axioms-gate-selftest: expected exactly the sorry theorem to be reported (log: $LOGS/build-axioms-gate-selftest.log)"
log "axioms-gate-selftest: the sorry theorem was reported, in $(( $(date +%s) - t0 ))s"
run axioms-gate lake env lean "$AXCHECK"
grep -q ': error' "$LOGS/build-axioms-gate.log" && fail "axioms-gate: lean reported an error (log: $LOGS/build-axioms-gate.log)"
grep -q 'GATE-AXIOMS-BAD' "$LOGS/build-axioms-gate.log" && fail "axioms-gate: a constant uses another axiom (log: $LOGS/build-axioms-gate.log)"
SUMM=$(flat "$LOGS/build-axioms-gate.log" | grep -oE 'GATE-AXIOMS checked=[0-9]+ bad=[0-9]+' || true)
[ "$(printf '%s\n' "$SUMM" | grep -c 'GATE-AXIOMS')" = 1 ] || fail "axioms-gate: expected one GATE-AXIOMS summary line (log: $LOGS/build-axioms-gate.log)"
CHECKED=${SUMM#*checked=}; CHECKED=${CHECKED%% *}
[ "$CHECKED" -gt 0 ] && [ "${SUMM##*bad=}" = 0 ] || fail "axioms-gate: $SUMM"
log "axioms-gate: $SUMM"

# 6. The axiom check, on a file outside the source tree (nothing is added to the package).
{
  for m in "${TOP_MODULES[@]}"; do echo "import $m"; done
  echo
  for t in "${TOP_THEOREMS[@]}"; do echo "#print axioms $t"; done
} > "$TMP/GateAxioms.lean"
run axioms lake env lean "$TMP/GateAxioms.lean"
grep -q ': error' "$LOGS/build-axioms.log" && fail "axioms: lean reported an error (log: $LOGS/build-axioms.log)"
TEXT=$(flat "$LOGS/build-axioms.log")
for t in "${TOP_THEOREMS[@]}"; do
  GOT=$(printf '%s' "$TEXT" | grep -oE "'$(re "$t")' depends on axioms: \[[^]]*\]" | head -n 1 | sed -E 's/^.*\[([^]]*)\]$/\1/' || true)
  [ -n "$GOT" ] || fail "axioms: no 'depends on axioms' line for $t (log: $LOGS/build-axioms.log)"
  log "axioms: $t: [$(axiom_set "$GOT")]"
  [ "$(axiom_set "$GOT")" = "$WANT_AXIOMS" ] || fail "axioms: $t: expected exactly [$WANT_AXIOMS]"
done

# 7. The tests of the statements.
run spec-tests lake build "${SPEC_TESTS[@]}"
grep -q 'error:' "$LOGS/build-spec-tests.log" && fail "spec-tests: lake reported an error (log: $LOGS/build-spec-tests.log)"
[ -n "$LAKE_CACHE" ] && log "Lake artefact cache now holds $(find "$LAKE_CACHE" -type f | wc -l) files: $LAKE_CACHE"
log "OK"
