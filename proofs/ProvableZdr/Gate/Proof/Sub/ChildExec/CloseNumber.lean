import ProvableZdr.Gate.Proof.Sub.ChildExec.SetupRead
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ParentReads
import ProvableZdr.Gate.Proof.Sub.Kept.SlotLooseFinal
import ProvableZdr.Gate.Proof.Pid1Prov.OutputSpill

namespace ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude
open Sub.Pid1FdSources Sub.Kept Sub.Pid1OpenSites

/-- The word read by each of the three post-fork close wrappers is its measured descriptor.
The two later words survive the preceding close and BSS reset. -/
private theorem close_loads (frame : Pid1FdsFrame) (bss : BssFdStepSrc) (c : ParentClose) :
    c.AtLoad (fun _ _ => True) := by
  let both := fun (_ : List Edge) (s : KernelState) => WordAt s 0x451094 7 ∧ WordAt s 0x45108c 5
  let last := fun (_ : List Edge) (s : KernelState) => WordAt s 0x451094 7
  have atInput : ParentClose.input.AtLoad both := by
    intro h s w inv src selected pc
    obtain ⟨writers, word⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ParentReads
      ProvableZdr.Gate.Proof.Sub.Pid1FdSources.after_fork) bss inv src selected pc
    exact ⟨⟨writers.1.2, writers.2⟩, word⟩
  have throughInput : ParentClose.input.Survives both := fun old words _ =>
    ⟨words (by decide) (by decide) old.1, words (by decide) (by decide) old.2⟩
  have atOutput : ParentClose.output.AtLoad last := fun inv src sel pc =>
    ParentClose.at_next frame bss throughInput atInput inv src sel pc
  have throughOutput : ParentClose.output.Survives last := fun old words _ => words (by decide) (by decide) old
  intro h s w inv src selected pc
  refine ⟨trivial, ?_⟩
  cases c with
  | input => exact (atInput inv src selected pc).2
  | output => exact (atOutput inv src selected pc).2
  | status => exact ParentClose.at_next frame bss throughOutput atOutput inv src selected pc

/-- The read end of the output pipe occupies slot 4. A PID-1 close while the child lives can
only take slot 2, 5 or 7, as identified by its actual saved caller and argument. -/
theorem closeNumberWhileLive (frame : Pid1FdsFrame) {h s w tid child parent entry}
    (inv : Invariant installed h s w) (tracked : outstandingChild h = some tid)
    (found : s.external.task? tid = some child) (saved : Launch.SavedCall h s parent entry 3) :
    ((Engine.syscallArguments entry.context).arg1.setWidth 32).toNat ∈ [2,5,7] := by
  have src := inv.sourceFacts
  have bss : BssFdStepSrc := fun before origin => Sub.Kept.SlotLoose.bssFdSlotsStep_of_spill Pid1Prov.outputSpill before origin.machine
  have here : Here s (Pid1Prov.savedIssueContext entry) :=
    .inr ⟨parent, entry, saved.found, saved.saved.elim Or.inl (fun b => Or.inr (.inl b)), rfl⟩
  have measured : Coverage.MeasuredEntry entry := by
    rcases saved.saved with pending | ⟨wait, blocked⟩
    · exact src.machine.pid1Ctx.pending saved.found pending
    · exact src.machine.pid1Ctx.blocked saved.found blocked
  obtain ⟨pc, ret, regs, _⟩ := measured
  have ip : (Pid1Prov.savedIssueContext entry).RIP.toNat = 0x400232 := by
    change (entry.returnPoint.rip - 2).toNat = _
    rw [ret]; change (pc + 2 - 2).toNat = _; rw [BitVec.add_sub_cancel]
    exact (by decide : ∀ r ∈ Coverage.syscallRows, r.2 = 3 → r.1 = 0x400232) _ regs.row saved.number
  obtain ⟨span, listed, lo, hi, stack⟩ := Sub.ChildReadEnds.ForkSlot.region inv src tracked found _ here
  rw [ip] at lo hi
  have heads : ∀ p ∈ Sub.ChildReadEnds.forkWaitSpans, p.lo ≤ 0x400232 → 0x400232 ≤ p.hi →
      p.chain = [ParentClose.input.caller] ∨ p.chain = [ParentClose.output.caller] ∨ p.chain = [ParentClose.status.caller] := by decide
  have slot (c : ParentClose) (atCaller : span.chain = [c.caller]) :
      ((Engine.syscallArguments entry.context).arg1.setWidth 32).toNat = c.fd := by
    have survives : c.Survives (fun _ _ => True) := fun _ _ _ => trivial
    exact ((privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ParentCloses
      ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ParentClose.at_issue) bss survives (close_loads frame bss c)
      inv src here ip (atCaller ▸ stack)).2
  rcases heads span listed lo hi with a | b | c
  · rw [slot .input a]; decide
  · rw [slot .output b]; decide
  · rw [slot .status c]; decide

end ProvableZdr.Gate.Proof.Sub.ChildExec
