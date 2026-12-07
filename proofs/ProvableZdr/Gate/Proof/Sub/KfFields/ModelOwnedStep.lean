import ProvableZdr.Gate.Proof.Sub.KfFields.ModelOwnedResume
import ProvableZdr.Gate.Proof.Sub.KfFields.CleanupStores
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Pause
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

namespace ProvableZdr.Gate.Proof.Sub.KfFields
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Fields.File7

/-- A cleanup checkpoint still holds its resources, including at the handoff to release. -/
theorem modelOwned_exit {h s w u answers tid task work r es} (inv : Invariant installed h s w)
    (mi : MachineInv s) (old : ModelMappingOwned s.external) (current : s.external.current = some tid)
    (found : s.external.task? tid = some task) (phase : task.phase = .exiting work)
    (ran : Syscalls.runOutcome s.external answers (Syscalls.advanceExit work) (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) : ModelMappingOwned u.external := by
  obtain ⟨index,facts⟩ := mi.procs
  cases stage : work.stage with
  | cleanup =>
    obtain ⟨out, mid, next, stores, nextStage, kernel⟩ :=
      CleanupStores.cleanup_result facts.waits current found stage ran
    rw [KernelFrame.completed_exit out done_,kernel]
    refine owned_modify (KernelFrame.Start.owned stores old) tid _ (fun _ => rfl) ?_
    intro t held
    rcases nextStage with cl | rel <;> simp_all [Task.holdsResources, Task.exitWork]
  | release => exact KernelFrame.release_step_owned inv mi old current found phase stage ran done_
  | notify =>
    have off : tid ≠ pid1 := by
      rintro rfl
      obtain ⟨p,atInit,_,alive,_⟩ := mi.pid1.pid1Process.task
      cases Option.some.inj (found.symm.trans atInit)
      simp [Task.exitWork, phase] at alive
    obtain ⟨out,changed⟩ := KernelFrame.exit_notify_result mi current found phase stage ran
    rw [KernelFrame.completed_exit out done_]
    exact owned_notify changed old facts.domain off found phase stage

theorem modelOwned_step_of_handlers {h s w u d es} (inv : Invariant installed h s w)
    (mi : MachineInv s) (old : ModelMappingOwned s.external)
    (raw : ∀ {tid answers r} (call : KernelData.PendingSyscall s.external tid),
      s.external.pendingSyscall? tid = some call → Engine.syscallNumber call.entry.context ≠ 57 →
      Engine.syscallNumber call.entry.context ≠ 34 →
      Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
        (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r → ModelMappingOwned r.kernel)
    (step : Engine.step P s d = .next u es) : ModelMappingOwned u.external := by
  cases d with
  | run i => exact modelOwned_run mi old step
  | schedule tid => exact modelOwned_schedule mi old step
  | resume tid a => exact OwnerRetry.modelOwned_resume mi old step
  | network id event => exact KernelFrame.owned_network old step
  | trigger id answers =>
    rw [VM.engine_trigger_unarmed id answers mi.timers.unarmed] at step
    contradiction
  | externalPipeEnd _ => external_pipe_end
  | reapExternal pid =>
    obtain ⟨_,facts⟩ := mi.procs
    rw [reapExternal_rejected facts.parents mi.pid1.pid1Process] at step
    contradiction
  | reply answers =>
    cases KernelFrame.reply mi step with
    | @syscall tid call r pending ran done_ _ _ ready safe _ _ fork _ _ _ _ _ _ _ _ _ _ =>
      apply owned_completion _ ready (KernelFrame.handler_unregistered mi call ran) safe done_
      by_cases nr : Engine.syscallNumber call.entry.context = 57
      · have parent : tid = pid1 := by
          apply Classical.byContradiction
          intro child
          have listed := mi.childCalls.pending_number child call
          rw [nr] at listed
          exact absurd listed (by decide)
        subst tid
        obtain ⟨_,facts⟩ := mi.procs
        exact owned_fork (fork nr) (facts.fork call pending nr) old
      by_cases pause : Engine.syscallNumber call.entry.context = 34
      · rw [(KernelFrame.pause_kernel call (pause ▸ ran)).1]
        exact owned_set old (Option.get_mem call.present) rfl (fun _ => rfl)
      exact raw call pending nr pause ran
    | @exit tid t work r cur found phase ran done_ _ _ _ _ _ _ _ =>
      exact modelOwned_exit inv mi old cur found phase ran done_
    | @start tid task ctx addr r _ _ _ ran done_ _ _ _ _ _ _ _ _ =>
      exact owned_start mi old ran done_

end ProvableZdr.Gate.Proof.Sub.KfFields
