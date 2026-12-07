import ProvableZdr.Gate.Proof.Files.Connect
import ProvableZdr.Gate.Proof.Files.Dispatch

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls

theorem PreservesProtocols.growing {α : Type} {body : SysM α} (preserves : PreservesProtocols body) :
    PreservesProtocols (growingStacks body) := by
  intro ctx value next old ran
  unfold growingStacks at ran
  dsimp only [StateT.run] at ran
  generalize fuelEq : ctx.answers.length + 1 = fuel at ran
  generalize stateEq : ctx.kernel = state at ran
  generalize answersEq : ctx.answers = answers at ran
  rw [stateEq] at old
  clear fuelEq stateEq answersEq
  induction fuel generalizing state answers with
  | zero => contradiction
  | succ fuel ih =>
    conv at ran => lhs; whnf
    split at ran
    · dsimp only at ran
      split at ran
      · apply ih _ _ _ ran
        unfold StackGrowth.grow
        split <;> exact old
      · contradiction
    · rename_i returned mid ok
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj ran)
      exact preserves (next := mid) old ok
    · contradiction

private theorem release_driver (space) : PreservesProtocols (Driver.releaseUnheld space) := by
  intro ctx v after prior ran
  cases v
  have same := (driver_frame ran).1
  intro id sock found
  exact prior id sock (by simpa only [KernelData.socket?,same] using found)

private theorem release_on_return {body : SysM Outcome} (keeps : PreservesProtocols body) :
    PreservesProtocols (withDriverReleaseOnReturn body) := by
  unfold withDriverReleaseOnReturn
  apply PreservesProtocols.bind keeps
  intro outcome
  cases outcome <;> dsimp only <;> first
    | apply PreservesProtocols.pure
    | apply PreservesProtocols.bind
      · exact PreservesProtocols.task
      · intro task
        exact PreservesProtocols.bind (release_driver task.space) (fun _ => PreservesProtocols.pure _)

/-- Dispatch of an outcome-returning handler includes a driver sweep after
normal returns. Blocking and exit outcomes go straight to the engine. -/
theorem dispatch_protocols {k nr raw answers cpu result handler}
    (which : catalog.lookup nr = some handler) (keep : PreservesProtocols (handler raw))
    (old : OnlyVsockSockets k) (ran : Syscalls.execute k nr raw answers cpu = .ok result) :
    OnlyVsockSockets result.kernel := by
  unfold Syscalls.execute at ran
  rw [which] at ran
  unfold runOutcome at ran
  dsimp only [bind,Except.bind] at ran
  split at ran <;> try contradiction
  rename_i pair tested
  obtain ⟨out,ctx⟩ := pair
  split at ran <;> try contradiction
  cases ran
  exact release_on_return keep old tested

theorem connect_dispatch_protocols {k args answers cpu result}
    (old : OnlyVsockSockets k) (ran : Syscalls.execute k 42 args answers cpu = .ok result) :
    OnlyVsockSockets result.kernel := by
  have which : catalog.lookup 42 = some (fun raw =>
    growingStacks (Socket.Connect.execute (Socket.Connect.Arguments.decode raw))) := rfl
  exact dispatch_protocols which (PreservesProtocols.growing (connect_protocols _)) old ran

end ProvableZdr.Gate.Proof.Files
