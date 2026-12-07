import ProvableZdr.Gate.Proof.Sub.KfFields.SpaceValidResume
import ProvableZdr.Gate.Proof.Sub.KfFields.CleanupStores
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Pause
import ProvableZdr.Gate.Proof.Machine.KernelFrame.ForkImage
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

namespace ProvableZdr.Gate.Proof.Sub.KfFields.SpaceValid
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Fields.File7

/-- A fork inserts the duplicate of its caller's valid space. -/
theorem valid_fork {s : KernelState} {tid answers r} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid) (nr : Engine.syscallNumber call.entry.context = 57)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (old : SpacesValid s.external) : SpacesValid r.kernel := by
  obtain ⟨_, result⟩ := KernelFrame.fork_image_result mi call nr ran
  cases result with
  | refused same _ => exact old.of_spaces (congrArg KernelData.spaces same)
  | made _ space _ built _ _ _ => exact (old.insert _ ((old _ _ space).duplicate _)).of_spaces built.spaces

/-- Exit work keeps every space valid: cleanup edits stores, release and notification only drop spaces. -/
theorem spacesValid_exit {h s w u answers tid task work r es} (inv : Invariant installed h s w)
    (mi : MachineInv s) (old : SpacesValid s.external) (current : s.external.current = some tid)
    (found : s.external.task? tid = some task) (phase : task.phase = .exiting work)
    (ran : Syscalls.runOutcome s.external answers (Syscalls.advanceExit work) (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) : SpacesValid u.external := by
  obtain ⟨index,facts⟩ := mi.procs
  cases stage : work.stage with
  | cleanup =>
    obtain ⟨out, mid, next, stores, nextStage, kernel⟩ :=
      CleanupStores.cleanup_result facts.waits current found stage ran
    rw [KernelFrame.completed_exit out done_,kernel]
    exact (start_valid stores old).of_spaces rfl
  | release => exact release_step_valid mi old current found stage ran done_
  | notify =>
    have off : tid ≠ pid1 := by
      rintro rfl
      obtain ⟨p,atInit,_,alive,_⟩ := mi.pid1.pid1Process.task
      cases Option.some.inj (found.symm.trans atInit)
      simp [Task.exitWork, phase] at alive
    obtain ⟨out,changed⟩ := KernelFrame.exit_notify_result mi current found phase stage ran
    rw [KernelFrame.completed_exit out done_]
    exact valid_notify changed old off

theorem spacesValid_step_of_handlers {h s w u d es} (inv : Invariant installed h s w)
    (mi : MachineInv s) (old : SpacesValid s.external)
    (raw : ∀ {tid answers r} (call : KernelData.PendingSyscall s.external tid),
      s.external.pendingSyscall? tid = some call → Engine.syscallNumber call.entry.context ≠ 57 →
      Engine.syscallNumber call.entry.context ≠ 34 →
      Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
        (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r → SpacesValid r.kernel)
    (step : Engine.step P s d = .next u es) : SpacesValid u.external := by
  cases d with
  | run i => exact spacesValid_run mi old step
  | schedule tid => exact spacesValid_schedule mi old step
  | resume tid a => exact ValidRetry.spacesValid_resume mi old step
  | network id event => exact valid_network old step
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
      apply valid_completion _ ready (KernelFrame.handler_unregistered mi call ran) safe done_
      by_cases nr : Engine.syscallNumber call.entry.context = 57
      · exact valid_fork mi call nr ran old
      by_cases pause : Engine.syscallNumber call.entry.context = 34
      · rw [(KernelFrame.pause_kernel call (pause ▸ ran)).1]
        exact valid_set old (Option.get_mem call.present) rfl (fun _ => rfl)
      exact raw call pending nr pause ran
    | @exit tid t work r cur found phase ran done_ _ _ _ _ _ _ _ =>
      exact spacesValid_exit inv mi old cur found phase ran done_
    | @start tid task ctx addr r _ _ _ ran done_ _ _ _ _ _ _ _ _ =>
      exact valid_start mi old ran done_

end ProvableZdr.Gate.Proof.Sub.KfFields.SpaceValid
