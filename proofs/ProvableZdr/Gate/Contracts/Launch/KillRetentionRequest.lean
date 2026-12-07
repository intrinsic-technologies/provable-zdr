import ProvableZdr.Gate.Contracts.Launch.KillRetention

namespace ProvableZdr.Gate.Contracts.Attempt
open ProvableZdr.Spec ProvableZdr.Spec.Gate LinuxUser
set_option quotPrecheck false
local notation "RequestStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.requestStep
local notation "ModifyAttempt" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.modifyAttempt

private theorem keep_other {i j n a q} (h : HasKill i n a) (active : a.active = some j)
    (row : a.attempts[j]? = some q) (fresh : q.kill.isSome = false)
    (f : Attempt → Attempt) : HasKill i n (ModifyAttempt a f) := by
  obtain ⟨r,lookup,recorded⟩ := h
  by_cases eq : i = j
  · subst j
    rw [lookup] at row
    cases row
    simp [recorded] at fresh
  · exact ⟨r,by simp [modifyAttempt_get,active,Ne.symm eq,lookup],recorded⟩

private theorem keep_terminal {i j n a q} (h : HasKill i n a) (act : a.active = some j)
    (row : a.attempts[j]? = some q) (fresh : q.kill.isSome = false) (f : Attempt → Attempt) :
    HasKill i n { (ModifyAttempt a f) with terminalKill := true } :=
  keep_other h act row fresh f

set_option maxHeartbeats 2500000 in
theorem HasKill.request {i j n a q} (h : HasKill i n a) (act : a.active = some j)
    (row : a.attempts[j]? = some q) (e : Edge) (c : Call) (res : Int) :
    HasKill i n (RequestStep a q e c res) := by
  rw [requestStep_def]
  generalize requestDeadlines = rd
  dsimp only [Id.run]
  repeat' split
  all_goals try exact h
  all_goals try apply HasKill.feed
  all_goals try exact h
  all_goals try (refine h.modify _ ?_; exact fun _ kill => kill)
  all_goals first
    | (refine keep_terminal h act row ?_ _; simp_all)
    | (refine keep_other h act row ?_ _; simp_all)

end ProvableZdr.Gate.Contracts.Attempt
