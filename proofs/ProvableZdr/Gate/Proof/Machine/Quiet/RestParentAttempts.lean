import ProvableZdr.Gate.Proof.Machine.Quiet.RestParentCalls
import ProvableZdr.Gate.Proof.Machine.Quiet.RestPipeRead

namespace ProvableZdr.Gate.Proof.QuietRest
open Spec Spec.Gate LinuxUser LinuxUserPrelude Contracts.Attempt

/-- No new delivery cut can begin or end at an edge whose child task is gone. -/
private theorem absent_deadline {e : Edge} (xs : List Edge) {tid : Tid} (gone : e.before.external.task? tid = none) :
    deadlinePrefix tid (xs ++ [e]) = deadlinePrefix tid xs := by
  cases cut : deadlinePrefix tid xs with
  | some saved => exact Extra.EngineReplay.cut_append _ cut
  | none =>
    apply deadlinePrefix_dead_append cut
    intro x mem
    obtain rfl := List.mem_singleton.mp mem
    rw [stillAlive_def, gone]
    rfl

/-- PID 1's reply or resume never selects or execs the attempt's child. If it is
already gone the old cut persists. A live child has no drain reads at the longer window. -/
theorem attempts_parent_response {h s w d u es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s d = .next u es) (quiet : NoEmission h s d u es)
    (response : (∃ a, d = .reply a) ∨ ∃ t a, d = .resume t a) (own : ¬ PeerDecision s d) :
    AttemptRefinement installed (history (h ++ [⟨s,d,u,es⟩])) := by
  cases on : (monAt installed h).active with
  | none => exact attempts_no_active inv quiet on
  | some i =>
    obtain ⟨q, row, _⟩ := (monitor_inv installed (history h)).active i on
    let e := Edge.mk s d u es
    have live : LiveDrains h e := live_drains_of_active inv
      (fun _ _ _ act atQ child has => active_live_drains inv quiet act atQ child has)
    refine attempts_of_transport (e := e) inv.endpoint.refined.attempts rfl ?_
      (fun _ got who => quiet_not_fork inv mi step quiet on row got who)
      (quiet_sinkRead_none inv quiet on row) ?_
    · change (monAt installed (h ++ [e])).attempts = _
      rw [quiet.2.2.2.2]
    · intro j old child atQ kid
      cases found : s.external.task? child with
      | some task => exact .inr (live j old child atQ kid (Option.isSome_of_eq_some found))
      | none =>
        have ne : pid1 ≠ child := by
          rintro rfl
          exact (by decide : ¬ 1 < pid1.val) ((inv.endpoint.refined.attempts.processes j old atQ).child _ kid).1
        refine .inl ⟨?_, ?_, absent_deadline _ found⟩
        · rcases response with ⟨a, rfl⟩ | ⟨t, a, rfl⟩
          · have cur : s.external.current = some pid1 := Classical.byContradiction own
            simp [e, childSelected, cur, ne]
          · have eq : t = pid1 := Classical.byContradiction own
            simp [e, childSelected, eq, ne]
        · rcases response with ⟨a, rfl⟩ | ⟨t, a, rfl⟩
          · have cur : s.external.current = some pid1 := Classical.byContradiction own
            simp [e, executed, cur, ne]
          · rfl

end ProvableZdr.Gate.Proof.QuietRest
