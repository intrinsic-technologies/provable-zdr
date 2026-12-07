import ProvableZdr.Gate.Proof.Sub.EmitCuts.WaitAttempts
import ProvableZdr.Gate.Proof.Sub.EmitCuts.Pending

namespace ProvableZdr.Gate.Proof.Sub.EmitCuts.CleanupReturn
open Spec Spec.Gate LinuxUser LinuxUserProofs Cleanup
open Pid1OpenSites.Launch

/-- An event at a PID-1 wait may collect the child. Window transport needs the
deadline cut at this edge and the monitor's row edit. -/
private theorem wait_rows {h s w d u es c i f} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s d = .next u es) (issued : IssuedCall h ⟨s,d,u,es⟩ c) (nr : c.nr = 61)
    (edit : (monAt installed (h ++ [⟨s,d,u,es⟩])).attempts = (monAt installed h).attempts.modify i f)
    (keep : ∀ x, Kept (f x) x) (time : ∀ x, (f x).t = x.t) :
    AttemptRefinement installed (history (h ++ [⟨s,d,u,es⟩])) := by
  let e : Edge := ⟨s,d,u,es⟩
  let a := history h
  let b := history (h ++ [e])
  have src := inv.endpoint.refined.attempts
  have number (k) (apart : 61 ≠ k) : ∀ q, e.call = some q → q.tid = pid1 → q.nr ≠ k := by
    intro q call _
    cases Option.some.inj (issued.observed.symm.trans call)
    rwa [nr]
  apply ParkedPid1.attempts_of_row_frame (edge := e) (a := a) (b := b)
  refine ⟨src,?_,Successor.sinkRead_none_of_nr (number _ (by decide))⟩
  intro j y now
  change (monAt installed (h ++ [e])).attempts[j]? = some y at now
  rw [edit] at now
  obtain ⟨x,old,agree⟩ := modify_lookup keep now
  have sameTime : y.t = x.t := by
    rw [Array.getElem?_modify] at now
    split at now <;> rw [old] at now <;> cases now <;> first | exact time _ | rfl
  have props : ParkedPid1.AttemptTraceFields x y := ⟨agree.beginAt.symm,agree.finishAt.symm,sameTime.symm,
    agree.pipes.symm,agree.drained.symm,agree.output.symm⟩
  have window : attemptEdges b x = attemptEdges a x ∨ attemptEdges b x = attemptEdges a x ++ [e] :=
    (privconst% ProvableZdr.Gate.Proof.Successor ProvableZdr.Gate.Proof.Successor.window_append) h e _ _
  have projected : childProjection b x = childProjection a x ∧
      ∀ run, childProjection b x = some run → ∀ z, beforeChild b x run.tid z → beforeChild a x run.tid z := by
    rcases window with stable | more
    · simp [childProjection,beforeChild,stable]
    cases child : x.child with
    | none => simp [childProjection,child]
    | some tid =>
      have other : tid ≠ pid1 := by
        rintro rfl
        exact (by decide : ¬ 1 < pid1.val) ((src.processes j x old).child _ child).1
      have acts : childSelected tid e = false ∧ executed e tid = false := by
        rcases Contracts.Attempt.call_cases issued.observed with ⟨ans,dec,cur⟩ | ⟨ans,dec⟩
        · change d = .reply ans at dec; subst d
          change s.external.current = some c.tid at cur
          simp [e,childSelected,executed,cur,issued.parent,Ne.symm other]
        · change d = .resume c.tid ans at dec; subst d
          simp [e,childSelected,executed,issued.parent,Ne.symm other]
      obtain ⟨proj,runTid,past⟩ := (privconst% ProvableZdr.Gate.Proof.Successor ProvableZdr.Gate.Proof.Successor.window_child)
        more child acts.1 acts.2 (wait_cut inv mi step issued nr tid other _)
      exact ⟨proj,fun run pr z => runTid run pr ▸ past z⟩
  refine ⟨x,old,props,agree.edges b ▸ window,(agree.projection b).trans projected.1,?_,?_⟩
  · intro run z pr before
    exact projected.2 run (agree.projection b ▸ pr) z (agree.before.mp before)
  · rw [agree.edges b]
    apply agree.processes
    have origin := src.processes j x old
    rcases window with stable | more
    · exact stable ▸ origin
    · exact more ▸ (privconst% ProvableZdr.Gate.Proof.Successor ProvableZdr.Gate.Proof.Successor.processes_snoc)
        origin (number _ (by decide))

theorem waitAttempts {h s w d u es c} (inv : Invariant installed h s w) (mi : MachineInv s)
    (site : gateSite h s d = .cleanup) (step : Engine.step P s d = .next u es) (emit : Emitting h s d)
    (issued : IssuedCall h ⟨s,d,u,es⟩ c) (nr : c.nr = 61) :
    AttemptRefinement installed (history (h ++ [⟨s,d,u,es⟩])) := by
  let e : Edge := ⟨s,d,u,es⟩
  have next : (monAt installed (h ++ [e])).attempts = (observe installed (monAt installed h) e).attempts := by
    simp [monAt,monitor,List.foldl_append]
  cases C1.waitChildReturn inv mi (machineInv_step inv mi step) site step emit issued nr with
  | kill seen _ _ =>
    cases Option.some.inj (issued.observed.symm.trans seen)
    simp at nr
  | @waitError args n i q tid seen negative active row child stream log =>
    have mon := observe_cleanup_wait_error active row stream (nsm_silent log) seen negative
    rw [show observe installed (monAt installed h) e = _ from mon] at next
    exact wait_rows (i := i) (f := fun x => {x with waitFailed := true}) inv mi step issued nr next (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩) (fun _ => rfl)
  | @collected tid args i q bytes seen active row child target flags copied stream log =>
    have mon := observe_cleanup_wait_success active row child stream (nsm_silent log) seen target flags copied
    rw [show observe installed (monAt installed h) e = _ from mon] at next
    exact wait_rows (i := i) (f := fun x => {x with waited := some (UInt32.ofNat (little bytes))}) inv mi step issued nr next (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩) (fun _ => rfl)

end ProvableZdr.Gate.Proof.Sub.EmitCuts.CleanupReturn
