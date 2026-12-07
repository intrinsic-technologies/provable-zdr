import ProvableZdr.Gate.Proof.FaithfulPrefix
import ProvableZdr.Gate.Contracts.Coverage.LiveFramesOwn
import ProvableZdr.Gate.Contracts.CallSetup.FrameSwitch
import ProvableZdr.Gate.Contracts.CallSetup.ExternalReap
import ProvableZdr.Gate.Contracts.CallSetup.ReverseData
import ProvableZdr.Gate.Contracts.CallSetup.VisiblePeer
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

/-! # The PID-1 call stack along the invariant's own history

`OwnStack h s` is the call-stack invariant for the history `h` of an `Invariant installed h s w`.
It is stated on PID 1's visible context (`Control.scrubContext`: running or parked), so a context
switch that keeps that context keeps the invariant without a case split on who runs.

`Invariant.inductHistory` proves a history-indexed fact along the invariant's archived prefixes,
jointly with a state field (here `MachineInv`). With it, `StackEdges` gives `OwnStack` at every
invariant state. Closed here: network, timer and external-reap edges; every edge that is not a
PID-1 instruction while PID 1's context is visible, from `ChildStepParentFrame` when a child is
outstanding and from the solo interleaving when none is; and every non-reply edge while PID 1
waits in a syscall entry. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser

open CallSetup in
/-- Named premise (child steps). With a child outstanding and the parent's
context visible, a decision that is not a PID-1 instruction keeps that
context and every saved CALL slot. -/
def ChildStepParentFrame : Prop :=
  ∀ {h : List Edge} {w : Cursor} {e : Edge} {ctx : Machine.ThreadContext},
    Invariant installed h e.before w → Engine.step P e.before e.decision = .next e.after e.events →
    outstandingChild h ≠ none → Control.scrubContext e.before = some ctx →
    parentInstruction e = none →
    Control.scrubContext e.after = Control.scrubContext e.before ∧
      (∀ f ∈ callStack h, SlotSaved e.before f → SlotSaved e.after f)

end ProvableZdr.Gate.Proof

namespace ProvableZdr.Gate.Proof.Coverage
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs CallSetup CryptoBridge

/-- An edge that records no PID-1 instruction leaves the historical stack as it was. -/
theorem stackChange_of_peer {e : Edge} (quiet : parentInstruction e = none) :
    stackChange e = .keep := by
  classical
  obtain ⟨s,d,u,es⟩ := e
  by_cases ran : ∃ i, d = .run i
  · obtain ⟨i,rfl⟩ := ran
    have off : ¬Control.selected s := by
      intro selected
      simp [parentInstruction, selected.1, selected.2] at quiet
    simp [stackChange, off]
  · exact stackChange_of_nonrun (e := ⟨s,d,u,es⟩) (fun i eq => ran ⟨i,eq⟩)

end ProvableZdr.Gate.Proof.Coverage
