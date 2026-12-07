import ProvableZdr.Gate.Contracts.Launch.ChildPremises

namespace ProvableZdr.Gate.Proof.ChildPremises
open Spec Spec.Gate LinuxUser

/-- Starting with no child, only a completed positive parent fork can open
a child lifetime. This applies to every shorter prefix by taking its edges. -/
theorem outstanding_none_before_fork (base prior : List Edge)
    (start : outstandingChild base = none)
    (noFork : ∀ e ∈ prior, ∀ c, e.call = some c → c.tid = pid1 → c.nr = 57 →
      ∀ n, c.result = some n → n ≤ 0) : outstandingChild (base ++ prior) = none := by
  induction prior generalizing base with
  | nil => simpa using start
  | cons e rest ih =>
    rw [← List.singleton_append, ← List.append_assoc]
    apply ih
    · rw [outstandingChild_snoc, start]
      cases obs : e.call with
      | none => simp [childAfter, obs]
      | some c =>
        by_cases who : c.tid = pid1
        · by_cases fork : c.nr = 57
          · cases res : c.result with
            | none => simp [childAfter, obs, who, fork, res]
            | some n =>
              have bound := noFork e (by simp) c obs who fork n res
              simp [childAfter, obs, who, fork, res, Int.not_lt.mpr bound]
          · by_cases wait : c.nr = 61
            · cases res : c.result <;> simp [childAfter, obs, who, wait, res]
            · simp [childAfter, obs, who, fork, wait]
        · simp [childAfter, obs, who]
    · intro x mem
      exact noFork x (List.mem_cons_of_mem _ mem)

/-- The caller's fork instruction lies strictly before the parent child
window. It supplies the initial empty lifetime for the wrapper prefix. -/
theorem empty_at_fork_call {h s w} (inv : Invariant installed h s w)
    (active : Control.selected s) (pc : s.RIP = 0x4037a5) : outstandingChild h = none := by
  cases child : outstandingChild h with
  | none => rfl
  | some tid =>
    have inside := inv.endpoint.refined.lifetime.parent tid child active.1 active.2
    rw [pc] at inside
    exact (show ¬ ChildWindow (0x4037a5 : BitVec 64).toNat by decide +kernel) inside |>.elim

end ProvableZdr.Gate.Proof.ChildPremises
