import P256.Proofs.Field.Inverse.SafeGcd.Boundary

namespace P256.Proofs.Field.Inverse.SafeGcd
open X86 X86.Machine X86.UserProcess X86Proofs

/-- Exact raw steps through a nested return. Every step advances the outer
runner, and only the last step reaches the callee's return boundary. -/
inductive ReturnPath [Bindings] (inner outer : ReturnBoundary) : Nat → RamState → RamState → Prop where
  | last {s t} (step : Machine.step s = some (.next t))
      (returned : AtBoundary inner t) (away : ¬ AtBoundary outer t) : ReturnPath inner outer 1 s t
  | cons {n s t u} (step : Machine.step s = some (.next t))
      (more : ¬ AtBoundary inner t) (away : ¬ AtBoundary outer t) (tail : ReturnPath inner outer n t u) :
      ReturnPath inner outer (1+n) s u

theorem advances_of_step [Bindings] {b : ReturnBoundary} {s t : RamState}
    (step : Machine.step s = some (.next t)) (away : ¬ AtBoundary b t) : Advances b 1 s t := by
  apply Advances.of_step step
  by_cases ip : t.RIP = b.rip
  · exact .inr (fun sp => away ⟨ip,sp⟩)
  · exact .inl ip

theorem ReturnPath.advances [Bindings] {inner outer : ReturnBoundary} {n s t}
    (p : ReturnPath inner outer n s t) : Advances outer n s t := by
  induction p with
  | last step _ away => exact advances_of_step step away
  | cons step _ away _ ih => exact (advances_of_step step away).trans ih

theorem ReturnPath.before [Bindings] {inner outer : ReturnBoundary} {n j s t}
    (path : ReturnPath inner outer n s t) (start : ¬ AtBoundary inner s) (lt : j < n) :
    ∃ a, Advances outer j s a ∧ Advances inner j s a ∧ ¬ AtBoundary inner a := by
  induction path generalizing j with
  | last step returned away =>
    obtain rfl : j = 0 := by omega
    exact ⟨_,(advances_zero _ _ _).mpr rfl,(advances_zero _ _ _).mpr rfl,start⟩
  | cons step more away tail ih =>
    cases j with
    | zero => exact ⟨_,(advances_zero _ _ _).mpr rfl,(advances_zero _ _ _).mpr rfl,start⟩
    | succ j =>
      obtain ⟨a,out,inn,off⟩ := ih more (by omega : j < _)
      exact ⟨a,by simpa only [Nat.add_comm 1] using (advances_of_step step away).trans out,
        by simpa only [Nat.add_comm 1] using (advances_of_step step more).trans inn,off⟩

private theorem runner_next [Bindings] {b : ReturnBoundary} {s t : RamState}
    (step : Machine.step s = some (.next t)) (away : ¬ AtBoundary b t) :
    Runner.step b s = some (.next t) := by
  simp only [Runner.step,step,Option.map_some]
  change some (if t.RIP == b.rip && t.GPR[4] == b.rsp then RunStepResult.returned t else .next t) = _
  simp [AtBoundary] at away
  split <;> simp_all

theorem path_of_return [Bindings] {inner outer : ReturnBoundary} {s final last : RamState} {m n : Nat}
    (start : ¬ AtBoundary inner s) (done : Returns inner m s final)
    (path : Advances outer n s last) (atLast : AtBoundary inner last) :
    ∃ count, ReturnPath inner outer count s final := by
  induction n generalizing m s with
  | zero =>
    cases (advances_zero _ _ _).mp path
    exact (start atLast).elim
  | succ n ih =>
    obtain ⟨t,one,away,rest⟩ := advance_head path
    cases m with
    | zero => cases done
    | succ m =>
      unfold Returns at done
      rw [run_succ] at done
      by_cases atRet : AtBoundary inner t
      · rw [step_return_of_boundary one atRet.1 atRet.2] at done
        cases done
        exact ⟨1,.last one atRet away⟩
      · rw [runner_next one atRet] at done
        obtain ⟨k,tail⟩ := ih atRet done rest
        exact ⟨1+k,.cons one atRet away tail⟩

end P256.Proofs.Field.Inverse.SafeGcd
