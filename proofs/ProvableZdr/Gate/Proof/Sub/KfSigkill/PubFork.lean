import ProvableZdr.Gate.Proof.Sub.KfSigkill.PubWalk
import ProvableZdr.Gate.Proof.Sub.KfSigkill.SigFork

/-! # `Rows` through PID 1's fork (57)

A fork adds one task and one group (`Procs.ForkRows`). The new group publishes nothing
(`ForkRows.alive`) and has no leader status (`fork_handler_signal_state`); every other task and group
is unchanged. The lookups are those of the parent's `fork_ranged`. -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs
open ProvableZdr.Gate.Proof.Frame.Publication

theorem fork_pub {base : KernelData} {s : KernelState} {args answers cpu r} (mi : MachineInv s)
    (m : Rows base s.external) (selected : s.external.current = some pid1)
    (dispatched : Syscalls.execute s.external 57 args answers cpu = .ok r) : Rows base r.kernel := by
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
  obtain ⟨_, noLeader⟩ := unmarked
  constructor
  · intro q st pub
    obtain ⟨p, found, status⟩ := Option.bind_eq_some_iff.mp pub
    simp only [KernelData.process?, rows.groups, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert] at found
    split at found
    · cases found
      rw [rows.alive] at status
      cases status
    · exact m.retained q st (Option.bind_eq_some_iff.mpr
        ⟨p, by simpa only [KernelData.process?, Std.TreeMap.get?_eq_getElem?] using found, status⟩)
  · intro q t p found grp
    rw [rows.task?_eq] at found
    simp only [KernelData.process?, rows.groups, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert] at grp
    split at grp
    · cases grp; exact noLeader
    · rename_i other
      split at found
      · cases found
        rw [rows.leader] at other
        exact absurd Std.ReflCmp.compare_self other
      · split at found
        · -- PID 1's settled row (`forkSettled`) keeps its group and exit work.
          obtain ⟨y, was, rfl⟩ := Option.map_eq_some_iff.mp found
          exact m.live q y p was (by simpa only [KernelData.process?, Std.TreeMap.get?_eq_getElem?, forkSettled] using grp)
        · exact m.live q t p found (by simpa only [KernelData.process?, Std.TreeMap.get?_eq_getElem?] using grp)

end ProvableZdr.Gate.Proof.KfSigkill
