import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ParentReturnRows
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ParentCallRows
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ParentHandlers
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ParentRetries
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.WalkStorage
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.WalkState

namespace ProvableZdr.Gate.Proof.Sub.ChildExecPath
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra Extra.ChildTrack KernelFrame

/-- An accepted PID-1 reply keeps the pre-exec child's pathname, code, stack and
stored control state across both the syscall handler and its user-mode completion. -/
theorem PathState.parent_reply_frame {h s w u tid p j answers es} (old : PathState s tid) (inv : Invariant installed h s w)
    (src : SourceFacts h s) (other : tid ≠ pid1) (live : outstandingChild h = some tid)
    (held : Holds rules tid p (.setup j) s) (parent : s.external.current = some pid1)
    (step : Engine.step P s (.reply answers) = .next u es) : KernelPath s u tid := by
  cases target : u.external.task? tid with
  | none => exact .absent target
  | some t =>
    cases KernelFrame.reply src.machine step with
    | @syscall id call r pending ran done_ =>
      cases Option.some.inj (parent.symm.trans call.selected)
      let frame := ParentFileMemory.complete src.machine call pending ran done_ (parent_handler_memory inv src live call ran)
      obtain ⟨before,was,_⟩ := (frame.pages src.machine.peerPages.2).tasks _ _ target
      have initial := ThreadRows.source old held was
      have raw := stored_parent_call inv src live other initial.stored call ran
      obtain ⟨⟨_,ready,restores⟩,executes⟩ := KernelFrame.handlerKept src.machine pending ran
      have finalRows := thread_parent_complete initial raw ready
        (handler_unregistered src.machine call ran pid1) restores (executes rfl) done_
      exact ThreadRows.targetWithOrigin finalRows (old.storage.fileFrame src.machine.peerPages.2 other frame)
        (fun _ _ _ => frame.task_read src.machine.peerPages.2 other old.storage.memory old.storage.regions old.storage.isolated target _)
    | @exit id task work r selected found phase =>
      cases Option.some.inj (parent.symm.trans selected)
      obtain ⟨t,entry,_,alive,_⟩ := src.machine.pid1.pid1Process.task
      cases Option.some.inj (entry.symm.trans found)
      simp [Task.exitWork,phase] at alive
    | start _ found phase => exact (src.extra.prefixRest.noStarting _ _ _ _ found phase).elim

theorem PathState.parent_reply {h s w u tid p j answers es} (old : PathState s tid) (inv : Invariant installed h s w)
    (src : SourceFacts h s) (other : tid ≠ pid1) (live : outstandingChild h = some tid)
    (held : Holds rules tid p (.setup j) s) (parent : s.external.current = some pid1)
    (step : Engine.step P s (.reply answers) = .next u es) : PathState u tid :=
  (old.parent_reply_frame inv src other live held parent step).toPathState

end ProvableZdr.Gate.Proof.Sub.ChildExecPath
