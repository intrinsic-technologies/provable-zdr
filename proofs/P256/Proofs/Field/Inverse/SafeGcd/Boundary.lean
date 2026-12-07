import X86Proofs.Program.Execution

namespace P256.Proofs.Field.Inverse.SafeGcd
open X86 X86.Machine X86.UserProcess X86Proofs

private theorem next_machine [Bindings] {b : ReturnBoundary} {s t : RamState}
    (next : Runner.step b s = some (.next t)) : Machine.step s = some (.next t) ∧ ¬ AtBoundary b t := by
  unfold Runner.step at next
  cases hs : Machine.step s with
  | none => simp [hs] at next
  | some result =>
    rw [hs] at next
    cases result with
    | next u =>
      change some (if u.RIP == b.rip && u.GPR[4] == b.rsp then RunStepResult.returned u else .next u) = _ at next
      split at next
      · cases next
      · rename_i away
        cases next
        exact ⟨rfl,fun ⟨ip,sp⟩ => away (by simp [ip,sp])⟩
    | _ => cases next

theorem advance_head [Bindings] {b : ReturnBoundary} {s t : RamState} {n : Nat}
    (path : Advances b (n+1) s t) :
    ∃ u, Machine.step s = some (.next u) ∧ ¬ AtBoundary b u ∧ Advances b n u t := by
  unfold Advances at path
  rw [run_succ] at path
  cases hs : Runner.step b s with
  | none => simp [hs] at path
  | some result =>
    rw [hs] at path
    cases result with
    | next u => exact ⟨u,(next_machine hs).1,(next_machine hs).2,path⟩
    | _ => cases path

/-- A runner known to advance past an alternative boundary to the real
return excludes that alternative at every prefix before the real return. -/
theorem prefix_avoids [Bindings] {real forbidden : ReturnBoundary} {s t r : RamState} {n j : Nat}
    (start : ¬ AtBoundary real s) (entry : ¬ AtBoundary forbidden s)
    (run : Advances forbidden n s t) (finish : AtBoundary real t)
    (upto : Advances real j s r) : ¬ AtBoundary forbidden r := by
  induction j generalizing n s with
  | zero =>
    cases (advances_zero _ _ _).mp upto
    exact entry
  | succ j ih =>
    cases n with
    | zero =>
      cases (advances_zero _ _ _).mp run
      exact (start finish).elim
    | succ n =>
      obtain ⟨a,firstA,offA,tailA⟩ := advance_head run
      obtain ⟨b,firstB,offB,tailB⟩ := advance_head upto
      cases Option.some.inj (firstA.symm.trans firstB)
      exact ih offB offA tailA tailB

end P256.Proofs.Field.Inverse.SafeGcd
