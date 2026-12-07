import ProvableZdr.Gate.Proof.Machine.Extra.CopyRanges
import ProvableZdr.Gate.Proof.Machine.Extra.RunResources
import ProvableZdr.Gate.Proof.MachineProcsRun

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

theorem separate_spaces {h s w} (inv : Invariant installed h s w) (mi : MachineInv s)
    {id other : Tid} {t v : Task} (ne : id ≠ other)
    (row : s.external.task? id = some t) (found : s.external.task? other = some v) : t.space ≠ v.space := by
  have init := inv.endpoint.refined.machine.images.taskSpace
  have peer := mi.peerPages.2.peers
  by_cases self : id = pid1
  · subst id
    rw [init _ row]
    exact (peer other v (Ne.symm ne) found).1.symm
  by_cases parent : other = pid1
  · subst other
    rw [init _ found]
    exact (peer id t self row).1
  obtain ⟨_, facts⟩ := mi.procs
  have i := facts.domain.task id (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some row))
  have j := facts.domain.task other (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some found))
  exact (ne (Option.some.inj ((i.resolve_left self).trans (j.resolve_left parent).symm))).elim

private def otherAt (k : KernelData) (id : Tid) (sid : AddressSpaceId) : Prop :=
  ∀ t, k.task? id = some t → t.space ≠ sid

private theorem other_tables {k u : KernelData} {id sid} (apart : otherAt k id sid)
    (same : u.tasks = k.tasks) : otherAt u id sid :=
  fun t row => apart _ (by simpa only [KernelData.task?, same] using row)

private theorem other_user {k : KernelData} {id sid} (apart : otherAt k id sid) :
    otherAt (k.modifyTask id fun t => {t with phase := .user}) id sid := by
  intro t hit
  simp only [task?_modifyTask] at hit
  obtain ⟨old, row, rfl⟩ := Option.map_eq_some_iff.mp hit
  exact apart old row

private theorem modified_space (k : KernelData) {i sid : AddressSpaceId} (other : i ≠ sid)
    (f : AddressSpace → AddressSpace) : (k.modifySpace i f).space? sid = k.space? sid := by
  simp [KernelData.modifySpace, KernelData.space?, Std.TreeMap.getElem?_modify, other]

private theorem growth_other (k : KernelData) {i sid : AddressSpaceId} (other : i ≠ sid)
    (start count perm kind) : (StackGrowth.grow k i start count perm kind).space? sid = k.space? sid := by
  unfold StackGrowth.grow
  split
  · rfl
  · rw [modified_space _ other]
    unfold KernelData.mapFreshPages
    rw [modified_space _ other]
    rfl

/-- Repairs can change only the running task's space. Backing writes may still
occur while it is running. -/
private theorem attempt_other_space {s u : KernelState} {id sid} (i : StepInputs)
    (owner : KernelData.UserExecution s.external id) (different : owner.task.space ≠ sid)
    (ran : Attempt.run P s owner i = .completed u ∨ Attempt.run P s owner i = .syscall u ∨
      ∃ trap, Attempt.run P s owner i = .trap trap u) : u.external.space? sid = s.external.space? sid := by
  have initial : otherAt s.external id sid := by
    intro t row
    cases Option.some.inj ((Option.get_mem owner.present).symm.trans row)
    exact different
  let Q := fun k : KernelData => k.space? sid = s.external.space? sid ∧ otherAt k id sid
  refine (Procs.attempt_invariant Q id ?_ ?_ ?_ i owner ran ⟨rfl, initial⟩).1
  · intro a b stamp fault executed old
    have frame := ProvableZdr.Gate.FrameProofs.generatedPlatformFrame a b stamp fault executed
    refine ⟨?_, ?_⟩
    · obtain ⟨_, eq | ⟨_, _, _, _, _, _, eq⟩⟩ := frame.changes <;> rw [eq] <;> exact old.1
    · intro t row
      obtain ⟨prior, was, keeps⟩ := (ChildKept.generated frame).tasks id t row
      exact keeps.1 ▸ old.2 _ was
  · intro k next fault t old row phase repaired
    unfold Attempt.repairWrite? at repaired
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at repaired
    obtain ⟨_, _, active, found, _, _, _, _, mid, copy, rfl⟩ := repaired
    have apart := old.2 active found
    have unchanged := Procs.copyFilePage_tables copy
    unfold KernelData.copyFilePage at copy
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at copy
    obtain ⟨_, _, ⟨_, _⟩, _, rfl⟩ := copy
    refine ⟨?_, other_user (other_tables old.2 unchanged.1)⟩
    exact (modified_space _ apart _).trans old.1
  · intro k next fault fails t old row phase growth
    obtain ⟨_, _, active, start, n, perm, kind, found, _, rfl⟩ := growStack?_eq_some growth
    exact ⟨(growth_other _ (old.2 _ found) _ _ _ _).trans old.1,
      other_user (other_tables old.2 (Procs.grow_tables k active.space start n perm kind).1)⟩

private theorem blocked_space {h s cursor u i es id t e w} (inv : Invariant installed h s cursor) (mi : MachineInv s)
    (step : Engine.step P s (.run i) = .next u es) (row : s.external.task? id = some t)
    (blocked : t.phase = .blocked e w) : u.external.space? t.space = s.external.space? t.space := by
  cases cur : s.external.current with
  | none => simp [Engine.step, cur] at step
  | some active =>
    simp only [Engine.step, cur, Option.isNone_some, Bool.false_and, Bool.false_eq_true, ite_false] at step
    cases pick : s.external.userExecution? active with
    | none => rw [pick] at step; contradiction
    | some owner =>
      have hit := Option.get_mem owner.present
      have apart : active ≠ id := by
        rintro rfl
        have user := Procs.user_of_isUser owner.user
        have same : owner.task = t := Option.some.inj (hit.symm.trans row)
        exact Task.Phase.noConfusion (user.symm.trans ((congrArg Task.phase same).trans blocked))
      have spaces := separate_spaces inv mi apart hit row
      simp only [pick] at step
      cases ran : Attempt.run P s owner i with
      | completed mid =>
        rw [ran] at step; cases step
        exact attempt_other_space i owner spaces (.inl ran)
      | syscall mid =>
        simp only [ran] at step
        cases caller : mid.external.userExecution? active with
        | none => rw [caller] at step; contradiction
        | some ref =>
          rw [caller] at step; cases step
          change mid.external.space? t.space = s.external.space? t.space
          exact attempt_other_space i owner spaces (.inr (.inl ran))
      | trap trap mid =>
        simp only [ran] at step
        cases found : mid.external.taskAt? active with
        | none => rw [found] at step; contradiction
        | some ref =>
          rw [found] at step
          obtain ⟨p, sig, _, _, rfl⟩ := accepted_trap_groupExit mi owner ran ref step
          have storage := KernelFrame.Stored.groupExit mid.external ref.task.process p (.killed sig true)
            (mid.external.threadsInOrder ref.task.process)
          simpa only [KernelData.space?, storage.spaces] using attempt_other_space i owner spaces (.inr (.inr ⟨_, ran⟩))
      | reject | gap => rw [ran] at step; contradiction

/-- A blocked task's buffer check survives every accepted peer instruction. -/
theorem run_copy_ranges {h s cursor u i es} (inv : Invariant installed h s cursor) (mi : MachineInv s)
    (step : Engine.step P s (.run i) = .next u es) : RunCopyRanges s u := by
  intro id t v e w row _ prior _ same _ _ args
  have space : u.external.space? v.space = s.external.space? t.space := by
    rw [← same]; exact blocked_space inv mi step row prior
  have files := (KernelFrame.run mi step).files.filesystem
  exact waitArgs_of_space space files args

/-- All eight stop facts survive an accepted instruction. -/
theorem run_step {h s cursor u i es} (inv : Invariant installed h s cursor) (mi : MachineInv s)
    (stop : KernelStop h s) (noStart : NoStarting s.external) (step : Engine.step P s (.run i) = .next u es) :
    KernelStop (h ++ [⟨s, .run i, u, es⟩]) u :=
  run_of_copy_ranges stop mi noStart step (run_copy_ranges inv mi step)

end ProvableZdr.Gate.Proof.Extra.KernelStop
