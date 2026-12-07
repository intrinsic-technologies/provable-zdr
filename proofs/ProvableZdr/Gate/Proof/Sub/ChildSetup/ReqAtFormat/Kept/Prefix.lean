import ProvableZdr.Gate.Proof.Sub.ChildSetup.ReqAtFormat.Kept.Rows
import ProvableZdr.Gate.Contracts.Launch.DeadlinesPrepPipes
import ProvableZdr.Gate.Contracts.Launch.ParentSilent
import ProvableZdr.Gate.Contracts.CallSetup.ParentVisibility
import ProvableZdr.Gate.Contracts.CallSetup.PhaseEntrySources

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup.ReqAtFormat
open Spec Spec.Gate LinuxUser Machine Census CallSetup Sub.Kept Launch

def prefixSpans := launchRow.live ++ launchRow.anchors ++ opcodeRow.live ++ opcodeRow.anchors

private def nextMeasured : StepKind → Bool
  | .ord _ (.fall p) | .ord _ (.callDirect p) => ReleasePC.reached p.toNat
  | .ord _ (.branch p f) => ReleasePC.reached p.toNat && f.toList.all (fun a => ReleasePC.reached a.toNat)
  | _ => false

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem measuredPrefix : All.allEntries.all (fun row =>
    !(prefixSpans.any (·.has row.1.toNat)) || nextMeasured row.2) = true := by
  rw [All.allEntries, List.all_flatten]
  kept_spans

private theorem prefixRun {h s w i u es} (inv : Invariant installed h s w) (sel : Control.selected s)
    (reached : ReleasePC.reached s.RIP.toNat = true) (atSpan : prefixSpans.any (·.has s.RIP.toNat) = true)
    (run : Engine.step P s (.run i) = .next u es) : Control.selected u ∧ ReleasePC.reached u.RIP.toNat = true := by
  obtain ⟨kind,member,spec⟩ := All.stepSpec_of_reached reached
  have ok := List.all_eq_true.mp measuredPrefix _ member
  simp only [atSpan, Bool.not_true, Bool.false_or] at ok
  cases kind with
  | sys => cases ok
  | ord se np =>
    obtain ⟨frame,_,dest⟩ := spec inv sel rfl run
    refine ⟨⟨frame.current.trans sel.1, by rw [frame.task]; exact sel.2⟩, ?_⟩
    cases np with
    | fall p | callDirect p => exact dest.1 ▸ ok
    | branch p f =>
      simp only [nextMeasured, Bool.and_eq_true] at ok
      obtain ⟨target,fall⟩ := ok
      rcases dest.2.2.2.2 with eq | ⟨addr,eq,ip,_⟩
      · exact eq ▸ target
      · subst f
        rw [ip]
        exact List.all_eq_true.mp fall _ (by simp)
    | callIndirect _ | rep _ | switch _ | ret => cases ok

/-- The interval starts with a visible parent, and its own instructions are all
ordinary measured instructions. Child accounting then agrees with the endpoint.
With that accounting the selected parent runs alone and all idle edges are silent. -/
theorem prefixActive {pre body a s w ctx}
    (path : DispatcherPath a body s) (inv : Invariant installed (pre ++ body) s w)
    (src : SourceFacts (pre ++ body) s) (seen : Control.scrubContext a = some ctx)
    (real : ReleasePC.reached ctx.RIP.toNat = true)
    (empty : outstandingChild (pre ++ body) = none)
    (positions : ∀ left e right, body = left ++ e :: right → ∀ c, Here e.before c →
      ReleasePC.reached c.RIP.toNat = true → prefixSpans.any (·.has c.RIP.toNat) = true) :
    outstandingChild pre = none ∧ (Control.selected a →
      (monAt installed (pre ++ body)).active = (monAt installed pre).active) := by
  induction path generalizing pre ctx with
  | nil => exact ⟨by simpa using empty, fun _ => by simp⟩
  | @cons a d u es tail s step _ path ih =>
    let e : Edge := ⟨a,d,u,es⟩
    obtain ⟨v,old⟩ := Receive.inv_step_source inv (front := pre) (e := e) rfl
    have facts := src_prefix src (pre := pre) (e := e) rfl
    have row0 := positions [] e tail rfl ctx (.inl seen) real
    have next : ∃ c, Control.scrubContext u = some c ∧ ReleasePC.reached c.RIP.toNat = true := by
      cases which : parentInstruction e with
      | none => exact ⟨_, idle_keeps_scrub Receive.pid1VisibleKept_closed old facts.machine step which seen, real⟩
      | some pc =>
        obtain ⟨j,dec,on,_⟩ := parentInstruction_source which
        change d = .run j at dec
        obtain rfl := Option.some.inj (seen.symm.trans (Control.activeContext on.1 on.2))
        obtain ⟨selected,measured⟩ := prefixRun old on real row0 (dec ▸ step)
        exact ⟨_,Control.activeContext selected.1 selected.2, measured⟩
    obtain ⟨c,vis,r⟩ := next
    obtain ⟨clean,active⟩ := ih (pre := pre ++ [e]) (by simpa [e] using inv)
      (by simpa [e] using src) vis r (by simpa [e] using empty) (fun l x t eq =>
        positions (e :: l) x t (by rw [eq]; rfl))
    have eqCh : outstandingChild (pre ++ [e]) = outstandingChild pre :=
      outstanding_visible_suffix (fun x mem => by
        obtain rfl := List.mem_singleton.mp mem
        exact ⟨_,ctx,seen,rfl⟩)
    refine ⟨eqCh ▸ clean, fun sel => ?_⟩
    have solo := Receive.solo_of_selected old sel (eqCh ▸ clean)
    have cap := Option.some.inj ((Control.activeContext sel.1 sel.2).symm.trans seen)
    subst ctx
    have one : Control.selected u ∧ (monAt installed (pre ++ [e])).active = (monAt installed pre).active := by
      by_cases ran : ∃ j, d = .run j
      · obtain ⟨j,rfl⟩ := ran
        exact ⟨(prefixRun old sel real row0 step).1,
          congrArg (·.active) (pid1_run_noEmission (h := pre) facts.machine sel.1 step).2.2.2.2⟩
      · obtain ⟨view,nc,_⟩ := nonrun_solo_silent_prep facts.machine solo (fun j eq => ran ⟨j,eq⟩) step
        obtain ⟨_,after⟩ := PhaseSrc.after_inv inv (pre := pre) (e := e) rfl
        exact ⟨selected_of_solo_prep (solo_of_quietView view solo),
          congrArg (·.active) (monAt_snoc_silent nc (nsm_silent view.nsm) after.endpoint.monitor)⟩
    simpa [e] using (active one.1).trans one.2

end ProvableZdr.Gate.Proof.Sub.ChildSetup.ReqAtFormat
