import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.ForkProjection
import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.ForkSetup
import ProvableZdr.Gate.Proof.Machine.HistoryInduction
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.PrepareAttempts

namespace ProvableZdr.Gate.Proof.Sub.PostForkAttempts
open Spec Spec.Gate LinuxUser
open Pid1OpenSites.Launch

theorem forkAttempts : ForkAttempts := by
  intro h s w d u es c n i q f inv step cs nr result row arr _ parent
  cases row with
  | fork ph nonzero sample child =>
    have src := inv.sourceFacts
    refine ⟨?_,forkLifetime inv src.machine step cs nr result nonzero child parent⟩
    obtain ⟨setup,bounds⟩ : q.setupFailed = false ∧ (n < 0 ∨ (1 < n ∧ n < pidMaxLimit)) := by
      rcases fork_observation_origin cs.call cs.tid nr with
        ⟨ans,decision,ref,pending,number⟩ | ⟨_,_,_,_,_,found,blocked,number⟩
      · change d = .reply ans at decision
        subst d
        have num : Engine.syscallNumber ref.entry.context = 57 := BitVec.eq_of_toNat_eq number
        obtain ⟨v,_,_,_,observed,bounds,_⟩ := Extra.ChildTrack.fork_return_state inv src.machine pending num step
        have same := Option.some.inj (cs.call.symm.trans observed)
        have r : c.result = some v.toInt := congrArg Call.result same
        cases Option.some.inj (result.symm.trans r)
        exact ⟨forkSetupPassed inv src pending num cs.active ph,bounds⟩
      · exact (src.machine.pid1Ctx.blocked_number found blocked number).elim
    let e : Edge := ⟨s,d,u,es⟩
    let r : Attempt := {q with child := if n > 0 then some ⟨n.toNat⟩ else none, parentFailed := decide (n < 0)}
    have window : attemptEdges (history (h ++ [e])) r = attemptEdges (history h) q ++ [e] :=
      active_edges (q := q) inv cs.active
    have killNone : q.kill = none := by
      cases hk : q.kill with
      | none => rfl
      | some k =>
        obtain ⟨_,got,_⟩ := (inv.endpoint.refined.attempts.processes i q cs.active.2).kill k hk
        rw [child] at got; contradiction
    have noRun : childProjection (history (h ++ [e])) r = none := by
      rcases bounds with neg | ⟨lo,hi⟩
      · have off : ¬n > 0 := by omega
        simp [r,childProjection,off]
      · let tid : Tid := ⟨n.toNat⟩
        have diff : tid ≠ pid1 := by
          intro eq; have one : n.toNat = 1 := congrArg Tid.val eq; omega
        have none_ := forkProjection (e := e) inv cs.active child diff rfl cs.call nr
        simpa only [r,tid,show n > 0 by omega,show ¬ n < 0 by omega,↓reduceIte,decide_false] using none_
    apply attempts_of_edit inv cs.active arr
    change RowFacts (history (h ++ [e])) r
    constructor
    · intro sink atSink
      obtain ⟨reader,origin⟩ := reader_append (e := e) inv cs.active (sink := sink) atSink
      exact ⟨reader,⟨origin.birth⟩⟩
    · intro run proj; rw [noRun] at proj; cases proj
    · intro _ run proj; rw [noRun] at proj; cases proj
    · constructor
      · intro tid has
        change (if n > 0 then some ⟨n.toNat⟩ else none) = some tid at has
        split at has
        · rename_i pos
          obtain rfl := Option.some.inj has
          have bound : n.toNat < pidMaxLimit := by omega
          refine ⟨show 1 < n.toNat by omega,bound,e,window ▸ List.mem_append_right _ List.mem_cons_self,c,cs.call,cs.tid,nr,?_⟩
          rw [result]; congr 1; exact (Int.toNat_of_nonneg (by omega)).symm
        · cases has
      · intro bad; change q.setupFailed = true at bad; rw [setup] at bad; cases bad
      · intro failed _
        have neg : n < 0 := of_decide_eq_true failed
        refine ⟨?_,e,window ▸ List.mem_append_right _ List.mem_cons_self,c,n,cs.call,cs.tid,nr,result,neg⟩
        change (if n > 0 then _ else _) = none
        rw [if_neg (by omega)]
      · intro k has; rw [show r.kill = none from killNone] at has; cases has

end ProvableZdr.Gate.Proof.Sub.PostForkAttempts
