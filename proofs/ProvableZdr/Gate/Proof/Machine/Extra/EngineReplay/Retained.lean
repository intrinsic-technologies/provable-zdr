import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Skipped
import ProvableZdr.Gate.Proof.Launch.AttemptMonitorHistory
import ProvableZdr.Gate.Proof.Engine

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser

/-- A silent instruction or schedule increments the observer position. -/
theorem monitorAtSilent {h : List Edge} {e : Edge} (call : e.call = none) (empty : e.events = [])
    (requests : e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests) :
    monAt installed (h ++ [e]) = {monAt installed h with pos := (monAt installed h).pos + 1} := by
  have ns := nsm_silent requests
  have idle (m : Monitor) : observe installed m e = m := by
    unfold observe
    rw [call,ns,empty]
    rfl
  simp [monAt,monitor,List.foldl_append,idle]

/-- The growing observation window retains exactly the decisions selecting this child. -/
def appendSelected (run : ChildRun) (e : Edge) : ChildRun :=
  {run with steps := run.steps ++ [e].filter (ChildSink.selected run.tid)}

private theorem uncutAppend {a b : Trace} {q : Attempt} {tid : Tid} {e : Edge}
    (child : q.child = some tid) (span : attemptEdges b q = attemptEdges a q ++ [e])
    (old : deadlinePrefix tid (attemptEdges a q) = none)
    (next : deadlinePrefix tid (attemptEdges b q) = none) (noExec : executed e tid = false) :
    childProjection b q = (childProjection a q).map (appendSelected · e) := by
  unfold childProjection
  simp only [child,Option.bind_eq_bind,Option.bind_some,next,old,Option.getD_none]
  rw [span]
  cases q.pipes[0]? <;> simp only [Option.bind_none,Option.bind_some,Option.map_none] <;> try rfl
  cases q.pipes[1]? <;> simp only [Option.bind_none,Option.bind_some,Option.map_none] <;> try rfl
  rw [List.dropWhile_append]
  generalize (attemptEdges a q).dropWhile (fun x => !executed x tid) = rest
  cases rest with
  | nil => simp [noExec,guard]; rfl
  | cons x xs => simp [appendSelected]; rfl

/-- If the monitor keeps its attempt rows and the edge neither commits an exec nor
delivers a deadline kill, only the current uncut row needs a simulation. Closed
and delivered rows reuse their earlier prefix, even if the same tid is reused.
A parked engine stays parked only if its group has a recorded fatal status. -/
theorem retainedStepWith {h : List Edge} {e : Edge} {w}
    (inv : Invariant installed h e.before w) (held : EngineReplay h e.before)
    (attempts : (monAt installed (h ++ [e])).attempts = (monAt installed h).attempts)
    (active : (monAt installed (h ++ [e])).active = (monAt installed h).active)
    (outstanding : outstandingChild (h ++ [e]) = outstandingChild h)
    (cut : ∀ tid window, deadlinePrefix tid (window ++ [e]) = deadlinePrefix tid window)
    (noExec : ∀ tid, executed e tid = false)
    (wasEngine : ∀ tid t, tid ≠ pid1 → e.after.external.task? tid = some t → t.exitWork = none →
      childExecutable e.after tid = some 4 → ∃ old, e.before.external.task? tid = some old ∧
        old.exitWork = none ∧ childExecutable e.before tid = some 4 ∧
        (Unkilled e.after tid ↔ Unkilled e.before tid) ∧
        (¬ Unkilled e.before tid → ∀ ctx, old.phase = .parked ctx → ∃ ctx', t.phase = .parked ctx'))
    (selected : ∀ (tid : Tid), 1 < tid.val → ChildSink.selected tid e = true → outstandingChild h = some tid)
    (advance : ∀ {i q run joint b req weights loaded past solo}, Recorded h i q run joint → Current h i q run.tid →
      runqLaunch gateElf b req weights run loaded →
      ProjectionPrefix run joint loaded run.steps past solo → NextSource run past e.before solo →
      ∃ past' next, ProjectionPrefix (appendSelected run e) joint loaded (appendSelected run e).steps past' next ∧
        NextSource (appendSelected run e) past' e.after next) :
    EngineReplay (h ++ [e]) e.after := by
  have windows := Launch.strictWindowInv_monAt installed h (fun k hk => Launch.send82Quiet_of_invariant inv k (Nat.le_of_lt hk))
  have span {i : Nat} {q : Attempt} (index : (monAt installed h).attempts[i]? = some q)
      (live : q.finishAt = none) := window_snoc (e := e) live live rfl (windows.lt i q index).1
  have keepCurrent {i : Nat} {q : Attempt} {tid : Tid} (index : (monAt installed h).attempts[i]? = some q)
      (live : q.finishAt = none) : Current (h ++ [e]) i q tid ↔ Current h i q tid := by
    simp only [Current,active,outstanding,span index live,cut]
  refine ⟨?_,?_,?_⟩
  · intro tid t child found alive engine
    obtain ⟨old,row,work,image,group,_⟩ := wasEngine tid t child found alive engine
    obtain ⟨i,q,run,joint,b,req,weights,loaded,who,rec,chosen,out,uncut,origin,launch⟩ :=
      held.locate tid old child row work image
    cases who
    have live := (windows.win.open_iff _ _ rec.attempt).mpr chosen
    have window := span rec.attempt live
    cases before : deadlinePrefix run.tid (attemptEdges (history h) q) with
    | none =>
      have after : deadlinePrefix run.tid (attemptEdges (history (h ++ [e])) q) = none := by
        rw [window,cut,before]
      have observed := (uncutAppend rec.channels.1 window before after (noExec _)).trans
        (congrArg (Option.map (appendSelected · e)) rec.projection)
      refine ⟨i,q,appendSelected run e,joint,b,req,weights,loaded,rfl,
        ⟨attempts.symm ▸ rec.attempt,observed,rec.started⟩,active.trans chosen,outstanding.trans out,
        ⟨fun _ => after,fun _ => group.mpr (uncut.mpr before)⟩,origin_snoc.mpr origin,?_⟩
      simpa only [runqLaunch,appendSelected,rec.started] using launch
    | some edges =>
      have same := projection_after_delivery rec.channels.1 rec.channels.1 rfl rfl window before
      have later : deadlinePrefix run.tid (attemptEdges (history (h ++ [e])) q) = some edges := by
        rw [window,cut,before]
      refine ⟨i,q,run,joint,b,req,weights,loaded,rfl,
        ⟨attempts.symm ▸ rec.attempt,same.trans rec.projection,rec.started⟩,active.trans chosen,
        outstanding.trans out,⟨fun awake => ?_,fun open_ => ?_⟩,origin_snoc.mpr origin,launch⟩
      · have open_ := uncut.mp (group.mp awake)
        rw [before] at open_
        contradiction
      · rw [later] at open_
        contradiction
  · intro tid t child found alive engine dead
    obtain ⟨old,row,work,image,group,kept⟩ := wasEngine tid t child found alive engine
    obtain ⟨ctx,phase⟩ := held.parked tid old child row work image (fun ok => dead (group.mpr ok))
    exact kept (fun ok => dead (group.mpr ok)) ctx phase
  · intro i q run joint rec b req weights loaded origin launch
    have prior : (monAt installed h).attempts[i]? = some q := attempts ▸ rec.attempt
    cases ended : q.finishAt with
    | some n => exact walkClosed held prior rec ended ((windows.lt i q prior).2 n ended) origin launch
    | none =>
      have window := span prior ended
      cases before : deadlinePrefix run.tid (attemptEdges (history h) q) with
      | some edges =>
        have same := projection_after_delivery rec.channels.1 rec.channels.1 rfl rfl window before
        have old : Recorded h i q run joint := ⟨prior,same ▸ rec.projection,rec.started⟩
        exact (walkAfterDelivery held old rec.channels.1 rec.channels.1 rfl rfl window before rec.attempt origin launch).2
      | none =>
        have after : deadlinePrefix run.tid (attemptEdges (history (h ++ [e])) q) = none := by rw [window,cut,before]
        have appendEq := uncutAppend rec.channels.1 window before after (noExec _)
        obtain ⟨old,proj,same⟩ := Option.map_eq_some_iff.mp (appendEq.symm.trans rec.projection)
        subst run
        have oldRow : Recorded h i q old joint := ⟨prior,proj,rec.started⟩
        have oldLaunch : runqLaunch gateElf b req weights old loaded := by
          simpa only [runqLaunch,appendSelected,oldRow.started] using launch
        obtain ⟨past,solo,p,source⟩ := held.walk oldRow (origin_snoc.mp origin) oldLaunch
        by_cases cur : Current h i q old.tid
        · obtain ⟨past',next,walk,post⟩ := advance oldRow cur oldLaunch p (source cur)
          exact ⟨past',next,walk,fun _ => post⟩
        · have skip : ChildSink.selected old.tid e = false := by
            cases picked : ChildSink.selected old.tid e with
            | false => rfl
            | true => exact (cur ⟨(windows.win.open_iff _ _ prior).mp ended,selected _ oldLaunch.2.1.child.1 picked,before⟩).elim
          have same : appendSelected old e = old := by simp [appendSelected,skip]
          rw [same]
          exact ⟨past,solo,p,fun here => (cur ((keepCurrent prior ended).mp here)).elim⟩

/-- `retainedStepWith` where every parked engine stays parked. -/
theorem retainedStep {h : List Edge} {e : Edge} {w}
    (inv : Invariant installed h e.before w) (held : EngineReplay h e.before)
    (attempts : (monAt installed (h ++ [e])).attempts = (monAt installed h).attempts)
    (active : (monAt installed (h ++ [e])).active = (monAt installed h).active)
    (outstanding : outstandingChild (h ++ [e]) = outstandingChild h)
    (cut : ∀ tid window, deadlinePrefix tid (window ++ [e]) = deadlinePrefix tid window)
    (noExec : ∀ tid, executed e tid = false)
    (wasEngine : ∀ tid t, tid ≠ pid1 → e.after.external.task? tid = some t → t.exitWork = none →
      childExecutable e.after tid = some 4 → ∃ old, e.before.external.task? tid = some old ∧
        old.exitWork = none ∧ childExecutable e.before tid = some 4 ∧
        (Unkilled e.after tid ↔ Unkilled e.before tid) ∧
        (∀ ctx, old.phase = .parked ctx → ∃ ctx', t.phase = .parked ctx'))
    (selected : ∀ (tid : Tid), 1 < tid.val → ChildSink.selected tid e = true → outstandingChild h = some tid)
    (advance : ∀ {i q run joint b req weights loaded past solo}, Recorded h i q run joint → Current h i q run.tid →
      runqLaunch gateElf b req weights run loaded →
      ProjectionPrefix run joint loaded run.steps past solo → NextSource run past e.before solo →
      ∃ past' next, ProjectionPrefix (appendSelected run e) joint loaded (appendSelected run e).steps past' next ∧
        NextSource (appendSelected run e) past' e.after next) :
    EngineReplay (h ++ [e]) e.after :=
  retainedStepWith inv held attempts active outstanding cut noExec
    (fun tid t child found alive engine =>
      let ⟨old,row,work,image,group,kept⟩ := wasEngine tid t child found alive engine
      ⟨old,row,work,image,group,fun _ => kept⟩)
    selected advance

end ProvableZdr.Gate.Proof.Extra.EngineReplay
