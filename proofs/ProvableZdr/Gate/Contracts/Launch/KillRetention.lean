import ProvableZdr.Gate.Contracts.Launch.KillRecord

namespace ProvableZdr.Gate.Contracts.Attempt
open ProvableZdr.Spec ProvableZdr.Spec.Gate LinuxUser
set_option quotPrecheck false
local notation "Feed" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.feed
local notation "ModifyAttempt" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.modifyAttempt

def HasKill (i : Nat) (n : Int) (a : Monitor) : Prop :=
  ∃ q, a.attempts[i]? = some q ∧ q.kill = some n

theorem HasKill.modify {i n a} (h : HasKill i n a) (f : Attempt → Attempt)
    (keep : ∀ q, q.kill = some n → (f q).kill = some n) : HasKill i n (ModifyAttempt a f) := by
  obtain ⟨q,row,kill⟩ := h
  by_cases active : a.active = some i
  · exact ⟨f q,by simp [modifyAttempt_get,active,row],keep q kill⟩
  · exact ⟨q,by simp [modifyAttempt_get,active,row],kill⟩

private theorem HasKill.push {i n a} (h : HasKill i n a) (r : Attempt) :
    ∃ q, (a.attempts.push r)[i]? = some q ∧ q.kill = some n := by
  obtain ⟨q,row,kill⟩ := h
  have lt := (Array.getElem?_eq_some_iff.mp row).1
  exact ⟨q,by simpa [Array.getElem?_push,lt,Nat.ne_of_lt lt] using row,kill⟩

/-- Ending an attempt and appending a new row both preserve the recorded
kill at its original index, even when the active index changes. -/
theorem HasKill.feed {i n a} (h : HasKill i n a) (input : Input) : HasKill i n (Feed a input) := by
  have aux (base : Monitor) (rows : base.attempts = a.attempts) :
      HasKill i n (ModifyAttempt base (fun q => {q with finishAt := some a.pos})) := by
    have kept : HasKill i n base := by simpa [HasKill,rows] using h
    exact kept.modify _ (fun _ kill => kill)
  rw [feed_def]
  simp only [Id.run]
  repeat' split
  all_goals first | exact h | exact h.push _ | exact aux _ rfl | exact (aux _ rfl).push _

end ProvableZdr.Gate.Contracts.Attempt
