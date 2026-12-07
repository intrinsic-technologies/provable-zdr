import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ParentRetryRows
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ParentHandlers
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ParentRetries
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.WalkStorage
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.WalkState

namespace ProvableZdr.Gate.Proof.Sub.ChildExecPath
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra Extra.ChildTrack KernelFrame

/-- Retrying PID 1's wait preserves the child's actual resume context,
including when the scheduler had selected the child before the retry. -/
theorem PathState.parent_resume_frame {h s u tid p j answers es} (old : PathState s tid)
    (src : SourceFacts h s) (other : tid ≠ pid1) (held : Holds rules tid p (.setup j) s)
    (step : Engine.step P s (.resume pid1 answers) = .next u es) : KernelPath s u tid := by
  cases found : u.external.task? tid with
  | none => exact .absent found
  | some t =>
    let frame := parent_resume_memory src.machine (src.extra.prefixData src.machine) step
    obtain ⟨_,_,_,_,_,_,_,_,_,history,_,_⟩ := (KernelFrame.resume src.machine step).trace
    obtain ⟨before,was,_⟩ := history.others _ _ other found
    have initial := ThreadRows.source old held was
    obtain ⟨r,_,eq⟩ := Resume.resume_cases step
    apply ThreadRows.targetWithOrigin (s := s) (u := u) (tid := tid) _
      (old.storage.fileFrame src.machine.peerPages.2 other (.of_parent frame))
      (fun _ _ _ => frame.task_read src.machine.peerPages.2 other old.storage.isolated found _)
    refine ⟨eq ▸ initial.cpu.external _,eq ▸ initial.setup.external _,
      stored_parent_resume src.machine other initial.stored step,?_⟩
    intro task hit user current
    obtain ⟨prev,row,_,phase,_⟩ := history.tasks _ _ hit
    obtain ⟨ready,regs⟩ := initial.live _ row (phase user) (history.current _ current)
    rw [eq]
    exact ⟨EngineProjection.ready_replaceKernel s r.kernel 0 true ready,regs⟩

theorem PathState.parent_resume {h s u tid p j answers es} (old : PathState s tid)
    (src : SourceFacts h s) (other : tid ≠ pid1) (held : Holds rules tid p (.setup j) s)
    (step : Engine.step P s (.resume pid1 answers) = .next u es) : PathState u tid :=
  (old.parent_resume_frame src other held step).toPathState

end ProvableZdr.Gate.Proof.Sub.ChildExecPath
