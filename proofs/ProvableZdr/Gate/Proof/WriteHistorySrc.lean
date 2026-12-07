import ProvableZdr.Gate.Proof.WriteHistory
import ProvableZdr.Gate.Contracts.Wire.WriteReplySelection
import ProvableZdr.Gate.Contracts.Sink.ResumeEdge
import ProvableZdr.Gate.Contracts.Coverage.KernelWalk
import ProvableZdr.Gate.Contracts.Reply.SavedEntryIssue
import ProvableZdr.Gate.Proof.Machine.ChildCaseSteps
import ProvableZdr.Gate.Proof.Machine.Pid1Phase
import ProvableZdr.Gate.Proof.Sub.Kept.OfSrc
import ProvableZdr.Gate.Proof.Sub.PhaseWindows.ParentFrameSrc

/-! # The pending write's history, from the source facts

`pending_write_history` (`WriteMachineHistory.lean`) feeds `first_write_path_of_saved` with
`reached_machineInv` and `childStepParentFrame`, both read off `Invariant.sourceFacts` at every
invariant state. `first_write_path_at` already takes those facts at the archived sources only
(its `X`), so with `X := SourceFacts` the archive of the write's own source facts supplies them:
`MachineInv` from `src_prefix`, the parent frame from `childStepParentFrame_src`, the saved
entry's issuing instruction from `EntryInterval.issuedSaved` at the archived source. This file
stays below `Machine/HistoryInduction`. -/

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser

/-- `write_reply_excludes_pending` (`WriteReplyEffects.lean`) with the child source facts as a
premise: the same three handler effects. -/
theorem write_reply_excludes_pending_on {h s w answers u es entry}
    (inv : Invariant installed h s w) (mi : MachineInv s) (source : Extra.ChildSource s)
    (step : Engine.step P s (.reply answers) = .next u es) :
    ¬SelectedPending u.external pid1 entry := by
  obtain ⟨_,procs⟩ := mi.procs
  exact reply_clears_selected_pending mi.seccomp procs.noNotification
    (Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions)
    (fun c found ran => ChildCases.childReplyHandler inv mi source c found ran)
    (fun sel found phase ran => ChildCases.childReplyExit inv mi sel found phase ran)
    (fun sel found phase ran => ChildCases.childReplyExec inv mi sel found phase ran) step

end ProvableZdr.Gate.Contracts.Wire

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser Contracts.Wire CallSetup

/-- A resume that leaves PID 1's entry selected and pending ran with PID 1 current
(`selected_pending_before_kept_resume` with `Pid1Phase.resume_kept`). -/
theorem resume_selected_current {h s w tid answers u es entry} (inv : Invariant installed h s w)
    (mi : MachineInv s) (step : Engine.step P s (.resume tid answers) = .next u es)
    (pending : SelectedPending u.external pid1 entry) : s.external.current = some pid1 := by
  obtain ⟨r,ran,kernel⟩ := Contracts.Sink.resume_run_result step
  exact (Pid1Phase.resume_kept inv mi ran).1.selected (kernel ▸ pending.1)

/-- The edge that introduces a saved entry of a history with source facts is a PID-1 instruction
two bytes before the entry's return point (`savedEntryIssue_of_machine` at one history). -/
theorem savedEntryIssue_src {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    ∀ {entry pre issue delay}, Contracts.Reply.EntryInterval h entry pre issue delay →
      ∃ pc, parentInstruction issue = some pc ∧ entry.returnPoint.rip = pc + 2 := by
  intro entry pre issue delay span
  obtain ⟨prior, snapshot⟩ := inv.prefix pre.length issue (by simp [span.split])
  have source : Invariant installed pre issue.before prior := by simpa [span.split] using snapshot
  exact span.issuedSaved source (Sub.Kept.src_prefix src span.split).machine

/-- `PendingWriteHistory` with the source facts of the write's source in place of `MachineInv s`. -/
theorem pending_write_history_src :
    ∀ {h s w d u es c pre issued old ch f next b j}, Invariant installed h s w → SourceFacts h s →
      PendingSend installed h ⟨s,d,u,es⟩ c w pre issued old ch f next b j →
      Engine.step P s d = .next u es → (Edge.mk s d u es).call = some c → c.tid = pid1 → c.nr = 1 →
      match d with
      | .reply _ => Nonempty (ReadyWritePath h pre issued)
      | .resume _ _ => ∃ z ∈ h.drop (pre.length+1), wireSyscallEntry issued z = true
      | _ => False := by
  intro h s w d u es c pre issued old ch f next b j inv src p _step call pid nr
  cases d with
  | reply answers =>
    exact first_write_path_at (X := SourceFacts) inv src.machine p call pid nr
      (fun cut => Sub.Kept.src_prefix src cut) (fun _ facts => facts.machine)
      (fun f prior facts accepted child shown => Sub.PhaseWindows.childStepParentFrame_src f prior facts
        accepted child shown)
      (fun span => savedEntryIssue_src inv src span)
      (fun prior facts mi accepted => write_reply_excludes_pending_on prior mi (facts.child prior) accepted)
      (fun prior _ mi accepted pending => resume_selected_current prior mi accepted pending)
  | resume tid a =>
    obtain ⟨who,_⟩ := Contracts.Attempt.call_resume rfl call
    cases who.symm.trans pid
    exact resumed_write_issue inv src.machine p call nr (fun span => savedEntryIssue_src inv src span)
  | _ => cases call

end ProvableZdr.Gate.Proof
