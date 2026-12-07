import ProvableZdr.Gate.Proof.Files.Departed
import ProvableZdr.Gate.Proof.Files.ExitMemory

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls

private theorem task_update (tid f) : PreservesProtocols
    (modifyKernel fun k => {k.modifyTask tid f with current := none}) := by
  intro ctx value next old ok
  cases ok; exact old

private theorem released {k : KernelData} (prior : OnlyVsockSockets k) (task : Task) {β : Type}
    (f : KernelData → SysM β) (step : ∀ u, OnlyVsockSockets u → PreservesProtocols (f u)) :
    PreservesProtocols (liftM ((k.releaseDeparted [task]).mapError Stop.gap) >>= f) := by
  intro ctx value next old ok
  rw [StateT.run_bind] at ok
  cases transition : k.releaseDeparted [task] with
  | error reason => rw [transition] at ok; cases ok
  | ok u =>
    rw [transition] at ok
    exact step u (release_departed_protocols prior (KernelData.releaseDepartedE_of_ok transition)) old ok

private theorem set_released {u : KernelData} (kept : OnlyVsockSockets u) :
    PreservesProtocols (setReleased u) := by
  intro ctx value next _ ok
  rw [setReleased_run] at ok
  cases ok
  exact kept

set_option maxHeartbeats 600000 in
/-- The first two stages of do_exit preserve a VSOCK-only socket table.
The cleanup stage includes the initial child-TID store of an exiting clone. -/
theorem exit_cleanup_release (work : Task.ExitWork) (clear : Option Bool)
    (stage : work.stage = .cleanup ∨ work.stage = .release) :
    PreservesProtocols (Exit.advance work clear) := by
  unfold Exit.advance
  refine PreservesProtocols.bind PreservesProtocols.current (fun tid => ?_)
  refine PreservesProtocols.bind PreservesProtocols.task (fun task => ?_)
  apply PreservesProtocols.withContext
  intro ctx old
  rcases stage with cleanup | release
  · rw [cleanup]
    dsimp only
    repeat' first
      | with_reducible apply write_user32_protocols
      | with_reducible apply exit_cleanup_protocols
      | with_reducible apply task_update
      | with_reducible apply PreservesProtocols.pure
      | with_reducible refine PreservesProtocols.bind ?_ (fun _ => ?_)
      | split
  · rw [release]
    dsimp only
    refine released ?_ _ _ (fun u kept =>
      PreservesProtocols.bind (set_released kept) (fun _ => PreservesProtocols.pure _))
    exact old

end ProvableZdr.Gate.Proof.Files
