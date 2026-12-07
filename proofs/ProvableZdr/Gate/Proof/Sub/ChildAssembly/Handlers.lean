import ProvableZdr.Gate.Proof.Sub.ChildFit.Dispatch
import ProvableZdr.Gate.Proof.Sub.ChildFit.FitAt
import ProvableZdr.Gate.Proof.Sub.ChildAssembly.Logs
import ProvableZdr.Gate.Proof.Sub.ChildAssembly.Dup2
import ProvableZdr.Gate.Proof.Machine.ChildPipe

/-!
# Piece G: the child's `pause`, `setresuid` and `setresgid`

These four calls are `Calm`, so from a `Fit` kernel their catalog runs have no socket output and
keep the NSM log (`execute_calm`).

* `pause` parks its caller (`Calm.blocking`); its result covers the handler only.
* `setresuid` and `setresgid` change the caller's credentials only (`Calm.modify_current`).
* `prlimit64` is in `Prlimit.lean`.
-/

namespace ProvableZdr.Gate.Proof.Sub.ChildAssembly
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs Walk
open ProvableZdr.Gate.Proof.Sub.ChildFit

variable {T : FileTableId}

namespace MiscWalk

theorem access (a : AddressSpace.Access) (addr count : Nat) :
    Calm T (checkUserAccess a addr count) :=
  Calm.of_reads (Reads.access a addr count) (Logs.access a addr count)

theorem fault (count reachable : Nat) : Calm T (checkShortCopyFault count reachable) :=
  Calm.of_reads (Reads.fault count reachable) (by unfold checkShortCopyFault; repeat' logs_step)

/-- A copy to user memory keeps `Keeps` and the selected task. -/
theorem keeps_copy {k next : KernelData} {addr bytes} (ok : k.copyToUser addr bytes = some next) :
    Keeps T k next ∧ next.current = k.current :=
  let rest := Rest.copy ok
  ⟨.of_quiet (Quiet.copy ok) rest.nsm (by rw [rest.kvm]), (Quiet.copy ok).current⟩

/-- One structural step of a `CalmFrom` walk. -/
macro "misc_from_step" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact CalmFrom.of_calm Calm.getState
  | with_reducible exact CalmFrom.of_calm Calm.answer
  | with_reducible apply CalmFrom.of_calm (Calm.ret _)
  | with_reducible apply CalmFrom.of_calm (Calm.stop _)
  | with_reducible exact CalmFrom.of_calm Calm.task
  | with_reducible exact CalmFrom.of_calm Calm.current
  | with_reducible exact CalmFrom.of_calm Calm.space
  | with_reducible exact CalmFrom.of_calm Calm.process
  | with_reducible apply CalmFrom.of_calm (Calm.required ..)
  | with_reducible apply CalmFrom.of_calm (access ..)
  | with_reducible apply CalmFrom.of_calm (fault ..)
  | with_reducible refine CalmFrom.getContext _ (fun _ _ _ => ?_)
  | with_reducible apply CalmFrom.branch
  | with_reducible refine CalmFrom.seq ?_ (fun _ => ?_)
  | split)

/-! ## `pause` -/

theorem pause_calm : Calm T Pause.execute := Calm.blocking .pause

/-! ## `setresuid` and `setresgid` -/

private theorem peekAnswer_calm : Calm T peekAnswer? := by
  unfold peekAnswer?; repeat' calm_step

private theorem peekError_calm : Calm T peekError? := by
  unfold peekError?
  repeat' first | with_reducible exact peekAnswer_calm | calm_step

/-- lean-x86's `Setresid.execute` also reads the ID map (`require .setresidMap`), the
caller's process, a peeked `EAGAIN` and an `ENOMEM` answer before it installs the credentials. -/
theorem setresid_calm (kind : Setresid.Kind) (raw : RawArguments) :
    Calm T (Setresid.execute kind raw) := by
  unfold Setresid.execute
  repeat' first
    | with_reducible exact Calm.task
    | with_reducible exact Calm.current
    | with_reducible exact Calm.process
    | with_reducible apply Calm.required
    | with_reducible exact Calm.errors _
    | with_reducible exact peekError_calm
    | (apply Calm.modify_current; intro; rfl)
    | calm_step

end MiscWalk

open MiscWalk

/-- `pause` 34 of a child: the handler's result has no socket output and keeps the NSM log. -/
theorem pausePiece : Pid1HoldsSockets → ChildCallQuiet 34 := by
  intro held h s w tid answers r call inv mi child gateClass selected pending number ran
  obtain ⟨init, initFound, fit⟩ := fit_at held inv mi child selected
  rw [number] at ran
  have which : catalog.lookup 34 = some (fun _ => Pause.execute) := rfl
  exact execute_calm which fit pause_calm ran

/-- `setresuid` 117 of a child. -/
theorem setresuidPiece : Pid1HoldsSockets → ChildCallQuiet 117 := by
  intro held h s w tid answers r call inv mi child gateClass selected pending number ran
  obtain ⟨init, initFound, fit⟩ := fit_at held inv mi child selected
  rw [number] at ran
  have which : catalog.lookup 117 = some (Handler.returning fun raw =>
      Setresid.execute .user raw) := rfl
  exact execute_calm which fit (Dup2Walk.map _ (setresid_calm _ _)) ran

/-- `setresgid` 119 of a child. -/
theorem setresgidPiece : Pid1HoldsSockets → ChildCallQuiet 119 := by
  intro held h s w tid answers r call inv mi child gateClass selected pending number ran
  obtain ⟨init, initFound, fit⟩ := fit_at held inv mi child selected
  rw [number] at ran
  have which : catalog.lookup 119 = some (Handler.returning fun raw =>
      Setresid.execute .group raw) := rfl
  exact execute_calm which fit (Dup2Walk.map _ (setresid_calm _ _)) ran

end ProvableZdr.Gate.Proof.Sub.ChildAssembly
