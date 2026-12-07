import ProvableZdr.Gate.Proof.Invariant

namespace ProvableZdr.Gate.Proof.Cleanup
open Spec Spec.Gate LinuxUser LinuxUserProofs

theorem reached_member_step {h s e} (reached : Reached installed h s) (mem : e ∈ h) :
    Engine.step P e.before e.decision = .next e.after e.events := by
  induction reached with
  | boot => simp at mem
  | snoc prior step ih =>
    rcases List.mem_append.mp mem with earlier | last
    · exact ih earlier
    · cases List.mem_singleton.mp last
      exact step

theorem reached_last_source {pre e s} (r : Reached installed (pre ++ [e]) s) :
    Reached installed pre e.before ∧ s = e.after := by
  generalize split : pre ++ [e] = hist at r
  cases r with
  | boot => simp at split
  | snoc prior _ =>
    have prev := List.append_inj_left' split rfl
    have edge := Option.some.inj (by simpa using congrArg List.getLast? split)
    cases prev
    cases edge
    exact ⟨prior,rfl⟩

theorem reached_observation_across {α : Sort _} (f : KernelState → α) {pre e middle s}
    (r : Reached installed ((pre ++ [e]) ++ middle) s)
    (keep : ∀ x ∈ middle, f x.after = f x.before) :
    f s = f e.after := by
  suffices aux : ∀ (xs : List Edge) (u : KernelState),
      Reached installed ((pre ++ [e]) ++ xs.reverse) u →
      (∀ x ∈ xs, f x.after = f x.before) →
      f u = f e.after by
    exact aux middle.reverse s (by simpa using r) (by simpa using keep)
  intro xs
  induction xs with
  | nil =>
    intro u ran _
    have h := reached_last_source (by simpa using ran : Reached installed (pre ++ [e]) u)
    rw [h.2]
  | cons x tail ih =>
    intro u ran preserves
    rw [List.reverse_cons,← List.append_assoc] at ran
    obtain ⟨prior,last⟩ := reached_last_source ran
    exact (congrArg f last).trans
      ((preserves x List.mem_cons_self).trans (ih x.before prior (fun y hy => preserves y (List.mem_cons_of_mem _ hy))))

theorem pid1_context_across {pre e middle s}
    (r : Reached installed ((pre ++ [e]) ++ middle) s)
    (keep : ∀ x ∈ middle, Control.scrubContext x.after = Control.scrubContext x.before) :
    Control.scrubContext s = Control.scrubContext e.after :=
  reached_observation_across Control.scrubContext r keep

/-- Recover the successor snapshot of an archived edge, including when it
is the last edge. Its successor state is fixed by the reached prefix. -/
theorem archived_edge_successor {pre e tail s w} (inv : Invariant installed (pre ++ e :: tail) s w) :
    ∃ v, Invariant installed (pre ++ [e]) e.after v := by
  cases tail with
  | nil =>
    have eq := (reached_last_source (e := e) inv.reached).2
    exact ⟨w,eq ▸ inv⟩
  | cons next rest =>
    have whole : pre ++ e :: next :: rest = (pre ++ [e]) ++ next :: rest := by simp
    obtain ⟨v,snap⟩ := inv.prefix (pre ++ [e]).length next (by rw [whole]; simp)
    have atNext : Invariant installed (pre ++ [e]) next.before v := by simpa only [whole,List.take_left] using snap
    exact ⟨v,(reached_last_source (e := e) atNext.reached).2 ▸ atNext⟩

end ProvableZdr.Gate.Proof.Cleanup
