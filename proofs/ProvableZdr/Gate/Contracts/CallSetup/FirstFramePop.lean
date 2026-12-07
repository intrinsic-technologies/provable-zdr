import ProvableZdr.Gate.Contracts.CallSetup.FrameInterval

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate

/-- Every prefix of this particular unmatched CALL's interval still
belongs to the same invocation, with its own list of younger frames. -/
theorem FrameInterval.take {body above} (span : FrameInterval body above) (n : Nat) :
    ∃ live, FrameInterval (body.take n) live := by
  induction span with
  | start => exact ⟨[],by simpa only [List.take_nil] using FrameInterval.start⟩
  | @keep body above e old action ih =>
    by_cases small : n ≤ body.length
    · rw [List.take_append_of_le_length small]; exact ih
    · rw [List.take_of_length_le (by simp; omega : (body ++ [e]).length ≤ n)]
      exact ⟨_,.keep old action⟩
  | @push body above e g old action ih =>
    by_cases small : n ≤ body.length
    · rw [List.take_append_of_le_length small]; exact ih
    · rw [List.take_of_length_le (by simp; omega : (body ++ [e]).length ≤ n)]
      exact ⟨_,.push old action⟩
  | @pop body above e g old action ih =>
    by_cases small : n ≤ body.length
    · rw [List.take_append_of_le_length small]; exact ih
    · rw [List.take_of_length_le (by simp; omega : (body ++ [e]).length ≤ n)]
      exact ⟨_,.pop old action⟩

private theorem no_younger {body live} (h : FrameInterval body live)
    (noPush : ∀ e ∈ body, ∀ f, stackChange e ≠ .push f) : live = [] := by
  induction h with
  | start => rfl
  | keep _ _ ih => exact ih (fun e mem => noPush e (List.mem_append_left _ mem))
  | push _ action _ => exact (noPush _ (by simp) _ action).elim
  | pop _ _ ih => cases ih (fun e mem => noPush e (List.mem_append_left _ mem))

/-- No earlier RET can pop this invocation's own frame. Every RET in the
interval has a strictly earlier younger push, even with intervening peers. -/
theorem FrameInterval.pop_after_push {body above before e after} (span : FrameInterval body above)
    (split : body = before ++ e :: after) (pop : stackChange e = .pop) :
    ∃ x ∈ before, ∃ g, stackChange x = .push g := by
  apply Classical.byContradiction
  intro none
  have noPush (x : Edge) (mem : x ∈ before) (g : CallFrame) (action : stackChange x = .push g) : False :=
    none ⟨x,mem,g,action⟩
  have eq : body = (before ++ [e]) ++ after := by simp [split]
  obtain ⟨live,cut⟩ := span.take (before ++ [e]).length
  rw [eq,List.take_append_of_le_length (Nat.le_refl _),List.take_length] at cut
  generalize old : before ++ [e] = whole at cut
  cases cut with
  | start => simp at old
  | keep prior action =>
    obtain ⟨rfl,rfl⟩ := List.append_singleton_inj.mp old
    rw [action] at pop; contradiction
  | push prior action =>
    obtain ⟨rfl,rfl⟩ := List.append_singleton_inj.mp old
    rw [action] at pop; contradiction
  | pop prior _ =>
    obtain ⟨rfl,rfl⟩ := List.append_singleton_inj.mp old
    cases no_younger prior noPush

end ProvableZdr.Gate.Proof.CallSetup
