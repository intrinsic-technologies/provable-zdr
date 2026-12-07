import ProvableZdr.Gate.Contracts.Wire.ReadFrameProtocol
import ProvableZdr.Gate.Contracts.Reply.ObserveShape
import ProvableZdr.Gate.Contracts.Receive.LoadMonitor

/-! The boot ledger uses the input-buffer lemmas of Pid1Entries.FrameBoundary below its entry-walk imports. -/

namespace ProvableZdr.Gate.Proof.Boot.InputBuffer
open Spec Spec.Gate LinuxUser Contracts.Wire
open Contracts.Attempt (advance_def emit_def pause_def noChild_def sealBeforeSleep_def sendFrame_def)
open Contracts.Reply (wireOf wiresOf rxc)

set_option quotPrecheck false
local notation "Advance" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.advance

/-- All monitor actions other than receiving bytes preserve an empty input buffer. -/
theorem step_empty {s : Session} {input : Input} (empty : s.pending = .empty)
    (noWire : wireOf input = .empty) : (step s input).pending = .empty := by
  have advanced : (Advance s input).pending = .empty := by
    rw [advance_def]
    split <;> (try simp only [noChild_def, sealBeforeSleep_def, sendFrame_def, emit_def, pause_def,
      Receive.rejectLoad_def]) <;> (repeat' split) <;>
      first | rfl | exact empty | simpa [wireOf, empty] using noWire
  unfold step
  rw [Receive.drain_short _ (by rw [advanced]; decide)]
  exact advanced

theorem inputs_empty {s : Session} {ins : List Input} (empty : s.pending = .empty)
    (noWire : wiresOf ins = .empty) : (ins.foldl step s).pending = .empty := by
  induction ins generalizing s with
  | nil => exact empty
  | cons i ins ih =>
    have size := congrArg ByteArray.size noWire
    change (wireOf i ++ wiresOf ins).size = 0 at size
    rw [ByteArray.size_append] at size
    have zero {b : ByteArray} (h : b.size = 0) : b = .empty :=
      ByteArray.ext (Array.eq_empty_of_size_eq_zero h)
    exact ih (step_empty empty (zero (by omega))) (zero (by omega))

theorem pending_snoc {h : List Edge} {e : Edge} (empty : (monAt installed h).session.pending = .empty)
    (noWire : (rxc installed e).getD .empty = .empty) :
    (monAt installed (h ++ [e])).session.pending = .empty := by
  obtain ⟨ins, session, _, wire, _⟩ := Contracts.Reply.observe_shape (monAt installed h) e
  change (monitor installed (history (h ++ [e]))).session.pending = .empty
  simp only [monitor, List.foldl_append, List.foldl_cons, List.foldl_nil]
  change (observe installed (monAt installed h) e).session.pending = .empty
  rw [session]
  exact inputs_empty empty (wire.trans noWire)

end ProvableZdr.Gate.Proof.Boot.InputBuffer
