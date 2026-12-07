import ProvableZdr.Gate.Proof.Sub.KfSigkill.RangedWalk
import ProvableZdr.Gate.Proof.Machine.ForkRows

/-! # `Ranged` through PID 1's fork

A fork adds a task and a group, so it is not a `SigStep` (`back`). It keeps `Ranged`: the new task
has no pending signal and no exit work (`Procs.ForkRows`), and the new group has no shared signal,
no committed exit and no leader status (`fork_handler_signal_state`). The lookups are those of
`ForkRows.raw`. -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs

theorem fork_ranged {s : KernelState} {args answers cpu r} (mi : MachineInv s)
    (selected : s.external.current = some pid1)
    (dispatched : Syscalls.execute s.external 57 args answers cpu = .ok r) (rs : Ranged s.external) :
    Ranged r.kernel := by
  obtain ⟨_, v, last, ran, same, _⟩ := ForkRows.result_raw mi selected dispatched
  rw [same]
  rcases fork_result_bounds _ _ _ ran with err | ⟨lo, hi⟩
  · rw [fork_nonpositive_keeps_kernel selected (Int.le_of_lt err) ran]
    exact rs
  obtain ⟨rest, packet, fresh⟩ := fork_answer_of_positive selected (by omega) ran
  obtain ⟨parent, entry, group, space, files, fs, caller, pending, proc, vm, table, context, spec⟩ :=
    fork_success_lookups ran
  let n := v.toInt.toNat
  have positive : 1 < n := by dsimp [n]; omega
  have small : n < pidMaxLimit := by dsimp [n]; omega
  obtain ⟨child, g, rows⟩ := Procs.fork_allocation_rows
    (c := {kernel := s.external, answers, cpu}) selected caller pending proc vm table context spec
    packet positive small fresh ran
  have converted : BitVec.ofNat 64 n = v := by
    change BitVec.ofInt 64 (Int.ofNat v.toInt.toNat) = v
    simp [Int.toNat_of_nonneg (show 0 ≤ v.toInt by omega)]
  have raw : Fork.execute.run {kernel := s.external, answers := .value n :: rest, cpu} =
      .ok (BitVec.ofNat 64 n, last) := by rw [converted, ← packet]; exact ran
  have unmarked := (fork_handler_signal_state selected caller pending proc vm table context spec
    n positive small fresh rest cpu raw).2.2.2.1
  have gAt : last.kernel.process? (⟨n⟩ : Tid).toProcessId = some g := by
    simp only [KernelData.process?, rows.groups, Std.TreeMap.get?_eq_getElem?]
    exact Std.TreeMap.getElem?_insert_self
  rw [gAt] at unmarked
  simp only [Option.any_some, Bool.or_eq_false_iff, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at unmarked
  obtain ⟨noExit, noLeader⟩ := unmarked
  have childWork : child.exitWork = none := by
    obtain ⟨ctx, ph⟩ := rows.parked
    simp [Task.exitWork, ph]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro q t found i mem
    rw [rows.task?_eq] at found
    split at found
    · cases found; rw [rows.signals] at mem; cases mem
    · split at found
      · -- PID 1's settled row (`forkSettled`) keeps its queue.
        obtain ⟨y, was, rfl⟩ := Option.map_eq_some_iff.mp found
        exact rs.pending q y was i mem
      · exact rs.pending q t found i mem
  · intro q t w found wk
    rw [rows.task?_eq] at found
    split at found
    · cases found; rw [childWork] at wk; cases wk
    · split at found
      · obtain ⟨y, was, rfl⟩ := Option.map_eq_some_iff.mp found
        exact rs.work q y w was wk
      · exact rs.work q t w found wk
  · intro pid p found i mem
    simp only [KernelData.process?, rows.groups, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert] at found
    split at found
    · cases found; rw [rows.shared] at mem; cases mem
    · exact rs.shared pid p (by simpa only [KernelData.process?, Std.TreeMap.get?_eq_getElem?] using found) i mem
  · intro pid p st found ge
    simp only [KernelData.process?, rows.groups, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert] at found
    split at found
    · cases found; rw [noExit] at ge; cases ge
    · exact rs.group pid p st (by simpa only [KernelData.process?, Std.TreeMap.get?_eq_getElem?] using found) ge
  · intro pid p st found le
    simp only [KernelData.process?, rows.groups, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert] at found
    split at found
    · cases found; rw [noLeader] at le; cases le
    · exact rs.leader pid p st (by simpa only [KernelData.process?, Std.TreeMap.get?_eq_getElem?] using found) le

end ProvableZdr.Gate.Proof.KfSigkill
