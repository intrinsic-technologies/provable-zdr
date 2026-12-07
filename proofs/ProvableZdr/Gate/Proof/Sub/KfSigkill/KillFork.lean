import ProvableZdr.Gate.Proof.Sub.KfSigkill.KillWalk
import ProvableZdr.Gate.Proof.Sub.KfSigkill.SigFork

/-! # `KillAt` through PID 1's fork (57)

A fork adds one task and one group (`Procs.ForkRows`) at a PID not in use (`pidInUse`), so neither is
the present child `tid` or its group; every other task and group is unchanged. The lookups are those
of `PubFork.fork_pub`. -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs

private theorem group_eq_of_compare {a b : ProcessId} (eq : compare a b = .eq) : a = b := by
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  simp only [Ord.compare, instOrdProcessId.ord, Ordering.then_eq] at eq
  exact congrArg ProcessId.mk (Std.LawfulEqCmp.eq_of_compare (cmp := compare) eq)

theorem fork_kill {base : KernelData} {tid : Tid} {s : KernelState} {args answers cpu r} (mi : MachineInv s)
    (m : KillAt base tid s.external) (present : (s.external.task? tid).isSome = true)
    (selected : s.external.current = some pid1)
    (dispatched : Syscalls.execute s.external 57 args answers cpu = .ok r) : KillAt base tid r.kernel := by
  obtain ⟨_, v, last, ran, same, _⟩ := ForkRows.result_raw mi selected dispatched
  rw [same]
  rcases fork_result_bounds _ _ _ ran with err | ⟨lo, hi⟩
  · rw [fork_nonpositive_keeps_kernel selected (Int.le_of_lt err) ran]
    exact m
  obtain ⟨rest, packet, fresh⟩ := fork_answer_of_positive selected (by omega) ran
  obtain ⟨parent, entry, group, space, files, fs, caller, pending, proc, vm, table, context, spec⟩ :=
    fork_success_lookups ran
  let n := v.toInt.toNat
  have positive : 1 < n := by dsimp [n]; omega
  have small : n < pidMaxLimit := by dsimp [n]; omega
  obtain ⟨child, g, rows⟩ := Procs.fork_allocation_rows
    (c := {kernel := s.external, answers, cpu}) selected caller pending proc vm table context spec
    packet positive small fresh ran
  have ne : (⟨n⟩ : Tid) ≠ tid := by
    intro eq
    rw [← eq] at present
    have grp : (s.external.signalGroup? ⟨n⟩).isSome = true := by
      unfold KernelData.signalGroup?
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp present
      rw [hx]
      rfl
    have used : s.external.pidInUse ⟨n⟩ = true := by
      unfold KernelData.pidInUse
      rw [grp, Bool.true_or]
    have notUsed : s.external.pidInUse ⟨n⟩ = false := fresh
    rw [used] at notUsed
    cases notUsed
  have neG : (⟨n⟩ : Tid).toProcessId ≠ tid.toProcessId := by
    intro eq
    apply ne
    obtain ⟨t⟩ := tid
    simp only [Tid.toProcessId, ProcessId.mk.injEq] at eq
    rw [eq]
  have grp : last.kernel.process? tid.toProcessId = s.external.process? tid.toProcessId := by
    simp only [KernelData.process?, rows.groups, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert]
    split
    · rename_i h
      exact absurd (group_eq_of_compare h) neG
    · rfl
  refine m.frame ⟨fun x found => ?_, fun _ _ _ => by rw [grp]⟩
  rw [rows.task?_eq] at found
  split at found
  · rename_i h
    exact absurd h ne
  · split at found
    · -- `tid` is PID 1: its settled row (`forkSettled`) keeps every `TaskStep` field.
      obtain ⟨y, was, rfl⟩ := Option.map_eq_some_iff.mp found
      exact ⟨y, was, TaskStep.refl y⟩
    · exact ⟨x, found, TaskStep.refl x⟩

end ProvableZdr.Gate.Proof.KfSigkill
