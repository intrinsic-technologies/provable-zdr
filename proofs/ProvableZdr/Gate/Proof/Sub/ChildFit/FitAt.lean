import ProvableZdr.Gate.Proof.Sub.ChildFit.Pieces

/-!
# `Fit` at a child's call

`fit_at : FitAt`. At a reached state with a selected task other than PID 1, `Fit` holds for PID 1's
descriptor table: every socket description is named by a descriptor of PID 1 (`Pid1HoldsSockets`),
there is no KVM object (`Pid1Facts.noKvm`), no child shares PID 1's table (`ChildOwnTable`), the
selected task is not PID 1, and PID 1's task exists (`Pid1ProcessFacts.task`).
-/

namespace ProvableZdr.Gate.Proof.Sub.ChildFit
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs

/-- Every socket description is named by a descriptor of PID 1's table. -/
theorem pinned_of_held {s : KernelState} {init : Task} (found : s.external.task? pid1 = some init)
    (sockets : SocketsInPid1Table s) : Pinned init.fileTable s.external := by
  intro id file sock opened target
  obtain ⟨fd, hit⟩ := sockets id file sock opened target
  simp only [descriptorId, found, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq] at hit
  obtain ⟨table, tabled, entry, slot, eq⟩ := hit
  exact ⟨table, fd, entry, tabled, slot, eq⟩

/-- Piece `FitAt`. -/
theorem fitAtSockets {s : KernelState} {tid : Tid} (held : SocketsInPid1Table s)
    (mi : MachineInv s) (child : tid ≠ pid1) (current : s.external.current = some tid) :
    ∃ init, s.external.task? pid1 = some init ∧ Fit init.fileTable s.external := by
  obtain ⟨init, found, _⟩ := mi.pid1.pid1Process.task
  refine ⟨init, found, pinned_of_held found held, mi.pid1.noKvm,
    fun other t ne got => mi.childFds.toChildFdTables.own other t init ne got found, ?_,
    ⟨init, found, rfl⟩⟩
  intro other selected
  obtain rfl : other = tid := Option.some.inj (selected.symm.trans current)
  exact child

theorem fit_at : FitAt := by
  intro held h s w tid inv mi child current
  exact fitAtSockets (held inv) mi child current

end ProvableZdr.Gate.Proof.Sub.ChildFit
