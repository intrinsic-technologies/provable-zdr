import ProvableZdr.Gate.Proof.Sub.Kept.PhaseSrc
import ProvableZdr.Gate.Proof.Sub.Kept.Closed
import ProvableZdr.Gate.Proof.Sub.Kept.BodyLengthCore
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.RequestSpans
import ProvableZdr.Gate.Proof.Sub.ChildSetup.ReqAtFormat.Launch.Quiet

/-! # The rows between the REQ/END entry and the launch header

PID 1's way from the entry `0x400e89` to the launch header `0x400eb5`, as rows of the kept-value
engine, each proved from the source facts (`Row.holds_src`):

* `beforeKind`, `beforeLength` and `head` (`RequestSpans.lean`) carry the record's
  kind, length, body, keys and counter from the entry to `gate_phase`'s REQ/END handler;
* `openedRow` starts at the return of the GCM open `0x401256` and reaches the accepted arm
  `0x4030e0`;
* `statusRow`, `savedRow` and `restoredRow` carry `gate_phase`'s status in `%rax`, `%r11` and
  `%rax` through its epilogue and `record_phase`'s tail to the `js` at `0x400ea5`;
* `tailRow` is the fall-through of that `js` and of the `je` at `0x400eaf`.

The last five keep the opened plaintext `0x4510c8 .. 0x4514c8`. `rowSource` reads a row at a live
position: the anchor step, the invariant and the source facts there, the kept registers and
bytes, and that PID 1 has completed no call since. -/

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup.ReqAtFormat
open Spec Spec.Gate LinuxUser LinuxUser.Machine Sub.Kept Sub.SealSite
open Pid1Entries.Request (chain)

/-- The request plaintext, where the GCM open leaves it. -/
def plainBytes : List (Nat × Nat) := [(0x4510c8, 0x4514c8)]

/-- From the open's return to the accepted arm. -/
def openedRow : Row where
  anchors := []
  returns := [.at 0x401256 chain]
  live := [⟨0x40125b, 0x40125d, chain⟩, .at 0x4030e0 chain]
  bytes := plainBytes

/-- `gate_phase`'s status in `%rax`, from the negative exit or the accepted arm to
`record_phase`'s `mov %rax,%r11`. -/
def statusRow : Row where
  anchors := [.at 0x4057dd chain, .at 0x4030e0 chain]
  live := [⟨0x4057e4, 0x4057f5, chain⟩, ⟨0x4030e2, 0x40310c, chain⟩,
    ⟨0x400025, 0x40002a, [0x400e9d]⟩]
  dead := [.at 0x4030db chain, .at 0x402bda chain]
  regs := [.rax]
  bytes := plainBytes

/-- The status in `%r11` across `record_phase`'s wipes. -/
def savedRow : Row where
  anchors := [.at 0x40002a [0x400e9d]]
  live := [⟨0x40002d, 0x400043, [0x400e9d]⟩, ⟨0x400047, 0x400082, [0x40003e, 0x400e9d]⟩]
  regs := [.r11]
  bytes := plainBytes

/-- The status back in `%rax`, to the `js` in `gate_main`. -/
def restoredRow : Row where
  anchors := [.at 0x400043 [0x400e9d]]
  live := [.at 0x400046 [0x400e9d], ⟨0x400ea2, 0x400ea5, []⟩]
  regs := [.rax]
  bytes := plainBytes

/-- The fall-through of the `js` at `0x400ea5` and of the `je` at `0x400eaf`. -/
def tailRow : Row where
  anchors := [.at 0x400ea5 []]
  live := [⟨0x400eab, 0x400eb5, []⟩]
  bytes := plainBytes

set_option maxRecDepth 100000
theorem openedRow_closed : openedRow.closed = true := by decide +kernel
theorem statusRow_closed : statusRow.closed = true := by decide +kernel
theorem savedRow_closed : savedRow.closed = true := by decide +kernel
theorem restoredRow_closed : restoredRow.closed = true := by decide +kernel
theorem tailRow_closed : tailRow.closed = true := by decide +kernel

/-- A closed row with no by-hand store, whose spans hold no SYSCALL and no crypto CALL, holds at a
state with source facts. -/
theorem rowHolds (r : Row) (closed : r.closed = true) (noHand : r.byHand = [])
    (never : ∀ p ∈ r.dead, Never p)
    (noSys : r.live.all PhaseSrc.noSys = true) (noCrypto : r.live.all PhaseSrc.noCrypto = true)
    {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) : r.Holds h s :=
  Row.holds_src r closed (by simp [noHand]) (fun p mem =>
    PhaseSrc.calls_quiet (List.all_eq_true.mp noSys _ mem) (List.all_eq_true.mp noCrypto _ mem))
    never inv src

/-- A row without `returns` at a live position: the anchor step, the invariant and the source
facts at its source, the kept registers and bytes, and the edges since, on which PID 1 completes
no call. -/
theorem rowSource (r : Row) (closed : r.closed = true) (noReturns : r.returns = [])
    (noHand : r.byHand = []) (never : ∀ p ∈ r.dead, Never p)
    (noSys : r.live.all PhaseSrc.noSys = true) (noCrypto : r.live.all PhaseSrc.noCrypto = true)
    (quiet : Coverage.syscallRows.all (fun row => !((r.live ++ r.anchors).any
      (fun p => decide (p.lo ≤ row.1) && decide (row.1 ≤ p.hi)))) = true)
    {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) (sel : Control.selected s)
    (on : ∃ p ∈ r.live, onSpan h (ThreadContext.capture s) p) :
    ∃ (pre : List Edge) (e : Edge) (q : Cursor) (i : StepInputs) (rest : List Edge),
      h = pre ++ e :: rest ∧ Invariant installed pre e.before q ∧ SourceFacts pre e.before ∧
      Control.selected e.before ∧
      (∃ p ∈ r.anchors, onSpan pre (ThreadContext.capture e.before) p) ∧
      Engine.step P e.before (.run i) = .next e.after e.events ∧
      (∀ reg ∈ r.regs, s.regValue reg = e.after.regValue reg) ∧
      (∀ a, r.Q a → Control.gateByte s a = Control.gateByte e.after a) ∧
      (∀ y ∈ e :: rest, QuietEdge y) ∧
      (∀ pre' x post, rest = pre' ++ x :: post → ∀ ctx', Here x.before ctx' →
        ReleasePC.reached ctx'.RIP.toNat = true →
        ∃ p ∈ r.live ++ r.anchors, onSpan (pre ++ e :: pre') ctx' p) := by
  obtain ⟨pre, e, q, rest, i, split, old, dec, active, anch, regs, bytes, stay, _⟩ :=
    rowHolds r closed noHand never noSys noCrypto inv src _ (here_capture sel) on
  rcases anch with ⟨_, pos⟩ | ⟨_, mem, _⟩
  · exact ⟨pre, e, q, i, rest, split, old, src_prefix src split, active, pos,
      PhaseSrc.anchor_step inv split dec, regs, bytes,
      since_quiet quiet (split ▸ src) dec stay, stay⟩
  · simp [noReturns] at mem

end ProvableZdr.Gate.Proof.Sub.ChildSetup.ReqAtFormat
