import ProvableZdr.Gate.Proof.Machine.Cut.TerminalPauseFiles
import ProvableZdr.Gate.Proof.Machine.Cut.LowPagesStep
import ProvableZdr.Gate.Proof.Skeleton.Pid1Frames
import ProvableZdr.Gate.Proof.Machine.Pid1PauseWait
import ProvableZdr.Gate.Proof.Sub.KfFields.TerminalAbsent
import ProvableZdr.Gate.Proof.Sub.KfFields.ReplyLowAbsent
import ProvableZdr.Gate.Proof.Sub.Kept.ChildIssues


/-! The low-page and terminal-pause fields at the target of an accepted edge. -/

namespace ProvableZdr.Gate.Proof.Cut
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup Census
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs X86Proofs.Lift

/-- F1: PID 1 blocked in `pause` (34) waits on `.pause` (`pid1_pause_wait`). -/
def Pid1PauseWaits : Prop :=
  ∀ {h s w}, Invariant installed h s w → PauseWaits s

/-- At a selected gate RET the invariant's own call stack heads at RSP with its slot saved. -/
theorem aligned_own {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (ret : Pid1Phase.RetSuccessor s) :
    ∃ f older, callStack h = f :: older ∧ stackPtr s = f.slot ∧ SlotSaved s f := by
  obtain ⟨f, older, cs, sp⟩ := ZdrInstance.pid1RetAlignedOwn inv sel ret.1 ret.2.1 ret.2.2
  exact ⟨f, older, cs, sp, ZdrInstance.pid1LiveFramesOwn inv f (cs ▸ List.mem_cons_self)⟩

/-- The resume walk's source facts, from the invariant's own record (`Invariant.extra`). -/
theorem resumeSource : ResumeSource := fun inv mi =>
  ⟨inv.extra.prefixData mi, _, inv.extra.pid1Writes.resume⟩

/-- F1 from `pid1_pause_wait` over the archive's sources. -/
theorem pid1PauseWaits : Pid1PauseWaits := fun inv => pid1_pause_wait inv.prefixMachineInv inv

/-- F2: without inode 7 there is no gate child. -/
theorem modelAbsentDomain : ModelAbsentDomain := fun inv mi missing =>
  Sub.KfFields.domain_of_model_absent inv mi missing

/-- F4: PID 1 never runs the child's `pause` SYSCALL. -/
theorem pid1ChildPauseUnrun : Pid1ChildPauseUnrun := Sub.Kept.pid1_not_at_pause

/-- No accepted reply adds a low page to PID 1's space. -/
theorem replyLowAbsent : ReplyLowAbsent := Sub.KfFields.replyLowAbsent

/-- `MachineCuts.lowPagesClear` at the target of every accepted decision. -/
theorem lowPagesClear_arrival {h s w d u es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s d = .next u es) :
    ∀ a, 0x1000 ≤ a → a < 0x3000 → Control.gateByte u a = none :=
  lowPagesClear_step replyLowAbsent resumeSource inv.prefixMachineInv inv mi step

/-- `MachineCuts.terminalPause` at the target of every quiet accepted decision, from F3. -/
theorem terminalPause_arrival (f3 : PauseSubGuard) {h s w d u es} (inv : Invariant installed h s w)
    (mi : MachineInv s) (target : MachineInv u) (step : Engine.step P s d = .next u es)
    (quiet : NoEmission h s d u es) :
    TerminalPauseContext u → TerminalPauseGuard installed (h ++ [Edge.mk s d u es]) u :=
  terminalPause_of_cut inv mi target quiet step (pid1PauseWaits inv) modelAbsentDomain
    (switchBounds_of_coverage Coverage.gateTransferCoverage_local Receive.pid1VisibleKept_closed
      (fun inv => reached_machineInv inv))
    (aligned_own inv) f3 pid1ChildPauseUnrun

end ProvableZdr.Gate.Proof.Cut
