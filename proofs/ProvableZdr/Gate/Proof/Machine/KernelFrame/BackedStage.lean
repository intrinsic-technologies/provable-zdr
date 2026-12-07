import ProvableZdr.Gate.Proof.Machine.KernelFrame.BackedRelease
import ProvableZdr.Gate.Proof.Machine.ProcessExitNotify

namespace ProvableZdr.Gate.Proof.KernelFrame.AllEntriesBacked
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls Procs

theorem exitStage {ctx last : Context} {tid task work child clear out}
    (h : AllEntriesBacked ctx.kernel) (f : HandlerState child ctx.kernel)
    (net : OnlyVsockSockets ctx.kernel) (init : Pid1ProcessFacts ctx.kernel)
    (quiet : Cleanup.Pid1SignalsQuiet ctx.kernel) (off : tid ≠ pid1)
    (selected : ctx.kernel.current = some tid) (owner : ctx.kernel.task? tid = some task)
    (ran : (Exit.advance work clear).run ctx = .ok (out,last)) : AllEntriesBacked last.kernel := by
  cases st : work.stage with
  | cleanup =>
    obtain ⟨_, mid, next, mem, eq⟩ := exit_cleanup_body f.facts selected owner st ran
    rw [eq]
    cases mem
    exact h.same
  | release =>
    obtain ⟨k, answers, events, growths, cpu⟩ := ctx
    rw [VM.exit_release_run k tid task work clear answers events growths cpu selected owner st] at ran
    let marked := VM.finishExitStage k tid work .notify
    cases released : marked.releaseDeparted [task] with
    | error err => rw [show (VM.finishExitStage k tid work .notify).releaseDeparted [task] = _ from released] at ran; contradiction
    | ok u =>
      rw [show (VM.finishExitStage k tid work .notify).releaseDeparted [task] = _ from released] at ran
      cases ran
      exact releaseDeparted (k := marked) h.same ⟨f.noKvm.files,f.noKvm.vms⟩ net
        (KernelData.releaseDepartedE_of_ok released)
  | notify =>
    obtain ⟨_, _, _, _, retired, ran⟩ := exit_notify_exact f.facts off selected owner st ran
    have choices := retired.finish_choices f.facts init quiet f.ready.actions off ran
    have same : AllEntriesBacked (VM.retireExitTask ctx.kernel tid task.process) := by
      unfold VM.retireExitTask KernelData.rememberLeader KernelData.retireSignalTarget
      repeat' first | exact h.same | split | dsimp only [Id.run]
    rcases choices with eq | eq <;> rw [eq] <;> exact same.same

end ProvableZdr.Gate.Proof.KernelFrame.AllEntriesBacked
