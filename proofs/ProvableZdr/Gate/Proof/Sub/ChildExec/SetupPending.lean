import ProvableZdr.Gate.Proof.Sub.ChildExec.LimitTrace
import ProvableZdr.Gate.Proof.Sub.KfFields.TaskPhases

namespace ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra Extra.ChildTrack Sub.ChildExecPath

/-- A pending view on an uninterrupted setup walk is a syscall of the selected
child. The scheduler cannot expose a completion of that entry on a peer step. -/
theorem pending_of_setup_view {h s w tid p j r} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (held : Holds rules tid p (.setup j) s) (inside : ¬ Outside s tid)
    (plain : ∀ t en code, s.external.task? tid = some t → t.phase ≠ .interrupted en code)
    (at_ : taskResume? s tid = some r) (pending : r.pending = true) :
    ∃ call : KernelData.PendingSyscall s.external tid, s.external.pendingSyscall? tid = some call ∧
      r = entryView call.entry := by
  cases row : s.external.task? tid with
  | none => simp [taskResume?,row] at at_
  | some t =>
    have awake {en} : ChildWaiting t.phase en → False := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildSetupWalkSource
      ProvableZdr.Gate.Proof.Sub.ChildExecPath.SetupFrame.no_wait) plain held inside row
    cases ph : t.phase with
    | syscall en =>
      have selected := (Sub.KfFields.TaskPhases.of_source inv src).pending tid t en row ph
      obtain ⟨call,lookup,_,entry⟩ := pendingSyscall?_of selected row ph
      refine ⟨call,lookup,?_⟩
      rw [entry]
      simpa [taskResume?,row,ph,entryView] using at_.symm
    | interrupted en code => exact (plain t en code row ph).elim
    | blocked en wait => exact (awake (.inl ⟨wait,ph⟩)).elim
    | user =>
      simp only [taskResume?,row,Option.bind_eq_bind,Option.bind_some,ph] at at_
      split at at_ <;> cases at_ <;> cases pending
    | _ => simp [taskResume?,row,ph] at at_ <;> subst r <;> cases pending

/-- If a non-reply edge has a setup child waiting for a syscall on entry,
its only possible effects are a socket event or selecting the current task. -/
theorem nonreply_pending {s u tid d es} (mi : MachineInv s) (call : KernelData.PendingSyscall s.external tid)
    (op : ∀ a, d ≠ .reply a) (step : Engine.step P s d = .next u es) :
    taskResume? u tid = taskResume? s tid ∧ (Edge.mk s d u es).call = none := by
  obtain ⟨current,found,phase⟩ := pendingSyscall_lookup call
  cases d with
  | reply a => exact (op a rfl).elim
  | run i => rw [VM.engine_run_pending i current found phase] at step; contradiction
  | resume id a => rw [VM.engine_resume_pending id a current found phase] at step; contradiction
  | schedule id =>
    by_cases same : id = tid
    · subst id
      obtain ⟨rfl,_⟩ := Procs.schedule_current_identity current step
      exact ⟨rfl,rfl⟩
    · rw [VM.engine_schedule_other_pending current found phase same] at step; contradiction
  | network id evt => exact ⟨(PeerView.network step tid).saved,rfl⟩
  | trigger _ _ | externalPipeEnd _ | reapExternal _ => exact (show False from KernelFrame.accepted mi step).elim

end ProvableZdr.Gate.Proof.Sub.ChildExec
