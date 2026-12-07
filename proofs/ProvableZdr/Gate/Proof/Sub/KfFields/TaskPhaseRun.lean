import ProvableZdr.Gate.Proof.Sub.KfFields.TaskPhaseGroup
import LinuxUserProofs.Step.Growth

namespace ProvableZdr.Gate.Proof.Sub.KfFields.TaskPhases
open Spec Spec.Gate LinuxUser LinuxUserProofs

private theorem attempt {s u : KernelState} {id} (i : StepInputs)
    (actor : KernelData.UserExecution s.external id) (old : Batch.TaskPhases s)
    (ran : Attempt.run P s actor i = .completed u ∨ Attempt.run P s actor i = .syscall u ∨
      ∃ trap, Attempt.run P s actor i = .trap trap u) :
    u.external.current = some id ∧ Peers id u.external := by
  have peers := Rows.peers (actor.selected ▸ iff_rows.mp old)
  apply Procs.attempt_invariant (fun k => k.current = some id ∧ Peers id k) id _ _ _ i actor ran
    ⟨actor.selected, peers⟩
  · rintro a b stamp fault executed ⟨cur, rest⟩
    obtain ⟨back, eq | ⟨n, t, trap, on, _, _, eq⟩⟩ :=
      (ProvableZdr.Gate.FrameProofs.generatedPlatformFrame a b stamp fault executed).changes
    · exact eq ▸ ⟨cur, rest⟩
    · change a.external.current = some n at on
      obtain rfl := Option.some.inj (cur.symm.trans on)
      rw [eq]
      refine ⟨cur, fun q away v hit => rest q away v ?_⟩
      rwa [task?_setTask, ite_eq_right (Ne.symm away)] at hit
  · rintro k v trap t ⟨cur, rest⟩ _ _ repaired
    unfold Attempt.repairWrite? at repaired
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at repaired
    obtain ⟨_, _, _, _, _, _, _, _, mid, copy, rfl⟩ := repaired
    obtain ⟨tasks, same⟩ := Procs.copyFilePage_tables copy
    refine ⟨same.trans cur, fun q away v hit => rest q away v ?_⟩
    rw [task?_modifyTask, ite_eq_right (Ne.symm away)] at hit
    simpa only [KernelData.task?, tasks] using hit
  · rintro k v trap fail t ⟨cur, rest⟩ _ _ growth
    obtain ⟨_, _, a, start, n, perm, kind, _, _, rfl⟩ := growStack?_eq_some growth
    obtain ⟨tasks, same⟩ := Procs.grow_tables k a.space start n perm kind
    refine ⟨same.trans cur, fun q away v hit => rest q away v ?_⟩
    rw [task?_modifyTask, ite_eq_right (Ne.symm away)] at hit
    simpa only [KernelData.task?, tasks] using hit

theorem run {s u i es} (mi : MachineInv s) (old : Batch.TaskPhases s)
    (step : Engine.step P s (.run i) = .next u es) : Batch.TaskPhases u := by
  cases cur : s.external.current with
  | none => simp [Engine.step, cur] at step
  | some tid =>
    simp only [Engine.step, cur, Option.isNone_some, Bool.false_and, Bool.false_eq_true, ite_false] at step
    cases pick : s.external.userExecution? tid with
    | none => rw [pick] at step; contradiction
    | some actor =>
      simp only [pick] at step
      cases outcome : Attempt.run P s actor i with
      | completed mid =>
        rw [outcome] at step
        cases step
        obtain ⟨on, peers⟩ := attempt i actor old (.inl outcome)
        apply iff_rows.mpr (peers.rows _)
        intro t row
        have phase := (run_completed_user outcome).1
        rw [row, Option.map_some, Option.some.injEq] at phase
        simpa only [phase, Allowed] using on
      | syscall mid =>
        simp only [outcome] at step
        cases found : mid.external.userExecution? tid with
        | none => rw [found] at step; contradiction
        | some caller =>
          rw [found] at step
          cases step
          obtain ⟨on, peers⟩ := attempt i actor old (.inr (.inl outcome))
          apply iff_rows.mpr
          intro q t hit
          change (mid.external.setTask tid _).task? q = some t at hit
          rw [task?_setTask] at hit
          split at hit
          · subst q; cases hit; exact on
          · rename_i away
            have held := peers q (Ne.symm away) t hit
            cases ph : t.phase <;> simp_all [Allowed]
      | trap trap mid =>
        simp only [outcome] at step
        cases target : mid.external.taskAt? tid with
        | none => rw [target] at step; contradiction
        | some ref =>
          rw [target] at step
          obtain ⟨proc, sig, _, _, rfl⟩ := accepted_trap_groupExit mi actor outcome ref step
          exact iff_rows.mpr (fatal (attempt i actor old (.inr (.inr ⟨_, outcome⟩))).2
            (TaskAt.lookup ref) _)
      | reject | gap => rw [outcome] at step; contradiction

end ProvableZdr.Gate.Proof.Sub.KfFields.TaskPhases
