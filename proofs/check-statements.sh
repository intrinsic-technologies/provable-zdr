#!/usr/bin/env bash
# proofs/check-statements.sh: the statement check of the gate's two theorems, with Lean alone.
#
#   proofs/check-statements.sh [--threads N] [--out DIR] [--max-export-gb G] [--controls-only]
#
#   --threads        LEAN_NUM_THREADS (default 8)
#   --out            a new directory for the logs and the exports (default build-logs/statements-<UTC>)
#   --max-export-gb  stop after the export if it is larger than G GB (default 40)
#   --controls-only  skip step 3 (hours of kernel replay) and run everything else
#
# Run it after build.sh, in the same workspace. It uses the toolchain's own tools: `leanexport`,
# `lake comparator` and Lean's kernel (`leanchecker`). No other kernel and no other tool runs.
#
# 1. The four small files of check/ are copied into ProvableZdr/ (deleted again on exit) and built:
#      GateChallenge         the two statements, proved by `sorry`; it imports only
#                            ProvableZdr.Spec.Gate.Statements, no proof module and no generated file
#      GateSolution          imports the two theorem modules, and adds nothing
#      GateChallengeSwapped  a control: the two statements swapped
#      GateControlAxiom      a control: both statements from an added axiom
# 2. `leanexport` writes the solution's closure and the challenge's.
# 3. `lake comparator --config check/gate-comparator.json` on the two exports: each theorem's
#    statement must be the challenge's over the same constants, its proof may use only propext,
#    Quot.sound and Classical.choice, and Lean's kernel must accept the whole export.
# 4. Three controls, each of which the comparator must reject (exit 1) for the stated reason:
#      wrong-statement  GateChallengeSwapped against the real solution
#      sorry-solution   the challenge as its own solution: sorryAx is not permitted
#      axiom-solution   GateControlAxiom as the solution: its axiom is not permitted
# Exit 0 when the comparator accepts and every control is rejected as expected.
#
# The comparator's own sandbox (bubblewrap) cannot start in most containers, so the comparator runs
# with --inadvisably-no-sandbox: run this script in a container or a virtual machine that holds
# nothing but this checkout and the toolchain.
set -euo pipefail
PROOFS=$(cd "$(dirname "$0")" && pwd)
THREADS=8 OUT= MAX_GB=40 CONTROLS_ONLY=0
while [ $# -gt 0 ]; do
  case "$1" in
    --threads) THREADS=$2; shift 2 ;;
    --out) OUT=$2; shift 2 ;;
    --max-export-gb) MAX_GB=$2; shift 2 ;;
    --controls-only) CONTROLS_ONLY=1; shift ;;
    -h|--help) sed -n '2,31p' "$0"; exit 0 ;;
    *) echo "check-statements.sh: unknown option $1" >&2; exit 2 ;;
  esac
done
[ -n "$OUT" ] || OUT=$PROOFS/build-logs/statements-$(date -u +%Y%m%dT%H%M%SZ)
[ -e "$OUT" ] && { echo "check-statements.sh: $OUT exists" >&2; exit 2; }
mkdir -p "$OUT/controls"
OUT=$(cd "$OUT" && pwd)
export LEAN_NUM_THREADS=$THREADS
log() { printf '[check-statements.sh %s] %s\n' "$(date -u +%H:%M:%S)" "$*"; }
fail() { log "FAILED: $*"; exit 1; }
cd "$PROOFS"
CONFIG=$PROOFS/check/gate-comparator.json
THEOREMS=(ProvableZdr.Gate.Proof.ZdrInstance.zdr ProvableZdr.Gate.Proof.FaithfulInstance.faithful)
AXIOMS=(propext Quot.sound Classical.choice)
for n in "${THEOREMS[@]}" "${AXIOMS[@]}"; do
  grep -qF "\"$n\"" "$CONFIG" || fail "$CONFIG does not name $n"
done
[ "$(grep -c 'Proof\.' "$CONFIG")" = "${#THEOREMS[@]}" ] || fail "$CONFIG names other theorems than this script"

# 1. The challenge, the solution and the two controls.
MODS=(GateChallenge GateSolution GateChallengeSwapped GateControlAxiom)
COPIED=()
cleanup() { for f in "${COPIED[@]}"; do rm -f "$f"; done; }
trap cleanup EXIT
for m in "${MODS[@]}"; do
  dst=$PROOFS/ProvableZdr/$m.lean
  [ -e "$dst" ] && { echo "check-statements.sh: $dst exists; not overwriting it" >&2; exit 2; }
  cp "$PROOFS/check/$m.lean" "$dst"
  COPIED+=("$dst")
done
log "build ${MODS[*]}"
lake build "${MODS[@]/#/ProvableZdr.}" > "$OUT/build.log" 2>&1 || { tail -n 30 "$OUT/build.log" >&2; fail "the build of the check modules"; }
LEAN_PATH_W=$(lake env printenv LEAN_PATH)
PREFIX=$(lean --print-prefix)
{ lean --version; lake --version; sha256sum "$PREFIX/bin/leanexport" "$PREFIX/bin/leanchecker"; } > "$OUT/tools.txt" 2>&1

# The names the comparator exports: Lake's built-ins, the theorems, the permitted axioms, the primitives.
TARGETS=(Quot Quot.mk Quot.lift Quot.ind "${THEOREMS[@]}" "${AXIOMS[@]}"
  Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor
  Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk Char
  optParam autoParam semiOutParam outParam)
export_mod() { # module file
  env LEAN_PATH="$LEAN_PATH_W" "$PREFIX/bin/leanexport" "$1" -- "${TARGETS[@]}" > "$2" 2> "$2.err" ||
    { tail -n 20 "$2.err" >&2; fail "leanexport $1"; }
}

# 2. The exports.
SOL=$OUT/solution-export.ndjson
CHAL=$OUT/controls/challenge.ndjson
log "export ProvableZdr.GateSolution (${#TARGETS[@]} targets)"
s=$(date +%s)
export_mod ProvableZdr.GateSolution "$SOL"
BYTES=$(stat -c %s "$SOL")
log "export done in $(( $(date +%s) - s ))s: $BYTES bytes, $(wc -l < "$SOL") lines, sha256 $(sha256sum "$SOL" | cut -d' ' -f1)"
[ "$BYTES" -le $(( MAX_GB * 1000000000 )) ] || fail "the export is over --max-export-gb $MAX_GB"
log "export ProvableZdr.GateChallenge"
export_mod ProvableZdr.GateChallenge "$CHAL"

# 3. The comparator on the two exports.
if [ "$CONTROLS_ONLY" = 1 ]; then
  log "--controls-only: the comparator on the solution is not run"
else
  log "lake comparator (statements, axioms, Lean's kernel)"
  s=$(date +%s)
  if lake comparator --inadvisably-no-sandbox --config "$CONFIG" \
      --challenge-from-export "$CHAL" --solution-from-export "$SOL" > "$OUT/comparator.log" 2>&1; then rc=0; else rc=$?; fi
  log "lake comparator exit $rc after $(( $(date +%s) - s ))s"
  [ "$rc" = 0 ] && grep -qF 'Your solution is okay!' "$OUT/comparator.log" ||
    { tail -n 30 "$OUT/comparator.log" >&2; fail "the comparator did not accept the solution (log: $OUT/comparator.log)"; }
fi

# 4. The controls.
C=$OUT/controls
log "controls: exports of the swapped challenge and the axiom solution"
export_mod ProvableZdr.GateChallengeSwapped "$C/challenge-swapped.ndjson"
export_mod ProvableZdr.GateControlAxiom "$C/axiom-solution.ndjson"
control() { # name challenge-export solution-export expected-message
  local rc
  if lake comparator --inadvisably-no-sandbox --config "$CONFIG" \
      --challenge-from-export "$2" --solution-from-export "$3" > "$C/$1.log" 2>&1; then rc=0; else rc=$?; fi
  log "control $1: exit $rc"
  [ "$rc" = 1 ] && grep -qF "$4" "$C/$1.log" ||
    { tail -n 20 "$C/$1.log" >&2; fail "control $1 was not rejected as expected (log: $C/$1.log)"; }
}
control wrong-statement "$C/challenge-swapped.ndjson" "$SOL" 'Challenge and solution theorem statement do not match'
control sorry-solution "$C/challenge.ndjson" "$C/challenge.ndjson" "Illegal axiom detected: 'sorryAx'"
control axiom-solution "$C/challenge.ndjson" "$C/axiom-solution.ndjson" "Illegal axiom detected: 'ProvableZdr.GateControl.statements'"
if [ "$CONTROLS_ONLY" = 1 ]; then log "OK (--controls-only: the three controls were rejected as expected)"; else
  log "OK: the comparator accepted the two theorems, and the three controls were rejected as expected"; fi
