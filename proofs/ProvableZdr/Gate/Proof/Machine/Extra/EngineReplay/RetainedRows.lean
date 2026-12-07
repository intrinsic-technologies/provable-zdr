import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.ParentActive
import ProvableZdr.Gate.TraceProofs.Projection

/-!
# Retention across an edge that updates attempt rows

`retainedStepWith` asks the monitor to keep its rows and active index. A PID-1 call updates the
active row's bookkeeping and can close it (`Rows`). The rows a projection reads keep their child,
pipes and begin, and a row closed at the edge still observes it. An active index after the edge
names an open old row, which was active before, or a new row without a child.
-/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser

theorem monAt_snoc (h : List Edge) (e : Edge) :
    (monAt installed (h ++ [e])).attempts = (observe installed (monAt installed h) e).attempts ∧
    (monAt installed (h ++ [e])).active = (observe installed (monAt installed h) e).active := by
  simp [monAt, monitor, List.foldl_append]

/-- A row open before the edge observes it, whether it stays open or closes at the edge. -/
theorem window_keep {h : List Edge} {e : Edge} {q q' : Attempt}
    (old : q.finishAt = none) (next : q'.finishAt = none ∨ q'.finishAt = some h.length)
    (same : q'.beginAt = q.beginAt) (started : q.beginAt < h.length) :
    attemptEdges (history (h ++ [e])) q' = attemptEdges (history h) q ++ [e] := by
  rcases next with next | next
  · exact window_snoc old next same started
  · simp only [attemptEdges,old,next,same,Option.getD_none,Option.getD_some]
    rw [List.take_of_length_le (by simp [history]),List.take_of_length_le (by omega)]
    exact Contracts.Attempt.drop_append_of_le _ (by omega)

/-- `uncutAppend` (Retained.lean, private) for a row whose projection fields are kept, copied. -/
private theorem uncutAppendRow {a b : Trace} {q q' : Attempt} {tid : Tid} {e : Edge}
    (child : q.child = some tid) (child' : q'.child = q.child) (pipes : q'.pipes = q.pipes)
    (span : attemptEdges b q' = attemptEdges a q ++ [e])
    (old : deadlinePrefix tid (attemptEdges a q) = none)
    (next : deadlinePrefix tid (attemptEdges b q') = none) (noExec : executed e tid = false) :
    childProjection b q' = (childProjection a q).map (appendSelected · e) := by
  unfold childProjection
  rw [child',pipes]
  simp only [child,Option.bind_eq_bind,Option.bind_some,next,old,Option.getD_none]
  rw [span]
  cases q.pipes[0]? <;> simp only [Option.bind_none,Option.bind_some,Option.map_none] <;> try rfl
  cases q.pipes[1]? <;> simp only [Option.bind_none,Option.bind_some,Option.map_none] <;> try rfl
  rw [List.dropWhile_append]
  generalize (attemptEdges a q).dropWhile (fun x => !executed x tid) = rest
  cases rest with
  | nil => simp [noExec,guard]; rfl
  | cons x xs => simp [appendSelected]; rfl

theorem projection_same {tr tr' : Trace} {q q' : Attempt} (child : q'.child = q.child)
    (pipes : q'.pipes = q.pipes) (edges : attemptEdges tr' q' = attemptEdges tr q) :
    childProjection tr' q' = childProjection tr q := by
  unfold childProjection
  rw [child,pipes,edges]

/-- The active attempt's child has executed inside the attempt's window. -/
def WindowExec (h : List Edge) (tid : Tid) : Prop :=
  ∃ i q x, (monAt installed h).attempts[i]? = some q ∧ (monAt installed h).active = some i ∧
    q.child = some tid ∧ x ∈ attemptEdges (history h) q ∧ executed x tid = true

/-- Copy of `exec_mem_of_projection` (CurrentImage.lean). -/
private theorem exec_mem_of_projection' {tr q run joint} (projected : childProjection tr q = some run)
    (start : run.jointStart = some joint) : ∃ exec ∈ attemptEdges tr q, executed exec run.tid = true := by
  unfold childProjection at projected
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at projected
  obtain ⟨tid,_,source,_,sink,_,projected⟩ := projected
  let es := attemptEdges tr q
  let cut := (deadlinePrefix tid es).getD es
  split at projected
  · simp only [Option.bind_eq_some_iff, Option.some.injEq] at projected
    obtain ⟨_,_,rfl⟩ := projected
    cases start
  next exec tail eq =>
    have eq : cut.dropWhile (fun e => !executed e tid) = exec :: tail := eq
    cases projected
    have head := List.head?_dropWhile_not (fun e => !executed e tid) cut
    rw [eq] at head
    have did : executed exec tid = true := by simpa using head
    have inCut : exec ∈ cut := (List.dropWhile_sublist _).subset (by rw [eq]; exact List.mem_cons_self ..)
    refine ⟨exec, ?_, did⟩
    cases bounded : deadlinePrefix tid es with
    | none => simpa only [cut,bounded,Option.getD_none] using inCut
    | some p =>
      have inP : exec ∈ p := by simpa only [cut,bounded,Option.getD_some] using inCut
      rw [(deadlinePrefix_cut bounded).1] at inP
      exact List.mem_of_mem_take inP

/-- `retainedStepWith` for an edge whose monitor update satisfies `Rows`. The active index and the
outstanding child are kept while a live engine remains; any later active index or outstanding
child was there before. -/
theorem retainedRowsStepWith {h : List Edge} {e : Edge} {w}
    (inv : Invariant installed h e.before w) (held : EngineReplay h e.before)
    (rows : Rows (monAt installed h) (observe installed (monAt installed h) e))
    (outBack : ∀ tid, outstandingChild (h ++ [e]) = some tid → outstandingChild h = some tid)
    (liveAct : ∀ tid t i, tid ≠ pid1 → e.after.external.task? tid = some t → t.exitWork = none →
      childExecutable e.after tid = some 4 → (monAt installed h).active = some i →
      (observe installed (monAt installed h) e).active = some i)
    (liveOut : ∀ tid t, tid ≠ pid1 → e.after.external.task? tid = some t → t.exitWork = none →
      childExecutable e.after tid = some 4 → outstandingChild h = some tid → outstandingChild (h ++ [e]) = some tid)
    (cut : ∀ tid, tid ≠ pid1 → ((∃ t, e.after.external.task? tid = some t ∧ t.exitWork = none ∧
      childExecutable e.after tid = some 4) ∨ WindowExec h tid) →
      ∀ window, deadlinePrefix tid (window ++ [e]) = deadlinePrefix tid window)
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
  obtain ⟨attEq,actEq⟩ := monAt_snoc h e
  have pos : (monAt installed h).pos = h.length := windows.win.pos_eq
  have keepAt {i : Nat} {q : Attempt} (prior : (monAt installed h).attempts[i]? = some q) :
      ∃ q', (monAt installed (h ++ [e])).attempts[i]? = some q' ∧ RowKeep h.length q q' := by
    obtain ⟨q',found,keep⟩ := rows.2.2.1 i q prior
    exact ⟨q',attEq ▸ found,pos ▸ keep⟩
  have oldAt {i : Nat} {q' : Attempt} (idx : (monAt installed (h ++ [e])).attempts[i]? = some q') (child : q'.child.isSome = true) :
      ∃ q, (monAt installed h).attempts[i]? = some q ∧ RowKeep h.length q q' := by
    cases prior : (monAt installed h).attempts[i]? with
    | none =>
      have none := rows.2.2.2 i q' prior (attEq ▸ idx)
      rw [none] at child
      cases child
    | some q =>
      obtain ⟨q'',found,keep⟩ := keepAt prior
      rw [idx] at found
      cases found
      exact ⟨q,rfl,keep⟩
  /- An active index after the edge names an open row, so its old row was open and active. -/
  have backAct {i : Nat} {q q' : Attempt} (prior : (monAt installed h).attempts[i]? = some q) (keep : RowKeep h.length q q')
      (idx : (monAt installed (h ++ [e])).attempts[i]? = some q')
      (now : (monAt installed (h ++ [e])).active = some i) :
      q'.finishAt = none ∧ q.finishAt = none ∧ (monAt installed h).active = some i := by
    have open' := rows.2.1 i q' (actEq ▸ now) (attEq ▸ idx)
    have open_ : q.finishAt = none := by
      rcases keep.finish with same | ⟨was,_⟩
      · exact same.symm.trans open'
      · exact was
    exact ⟨open',open_,(windows.win.open_iff _ _ prior).mp open_⟩
  refine ⟨?_,?_,?_⟩
  · intro tid t child found alive engine
    obtain ⟨old,row,work,image,group,_⟩ := wasEngine tid t child found alive engine
    obtain ⟨i,q,run,joint,b,req,weights,loaded,who,rec,chosen,out,uncut,origin,launch⟩ :=
      held.locate tid old child row work image
    cases who
    have act' : (monAt installed (h ++ [e])).active = some i :=
      actEq.trans (liveAct run.tid t i child found alive engine chosen)
    have out' := liveOut run.tid t child found alive engine out
    have live := (windows.win.open_iff _ _ rec.attempt).mpr chosen
    obtain ⟨q',idx,keep⟩ := keepAt rec.attempt
    have open' := (backAct rec.attempt keep idx act').1
    have window := window_keep (e := e) live (.inl open') keep.beginAt (windows.lt i q rec.attempt).1
    have ch := rec.channels
    have child' : q'.child = some run.tid := keep.child.trans ch.1
    cases before : deadlinePrefix run.tid (attemptEdges (history h) q) with
    | none =>
      have after : deadlinePrefix run.tid (attemptEdges (history (h ++ [e])) q') = none := by
        rw [window,cut _ child (.inl ⟨t,found,alive,engine⟩),before]
      have observed := (uncutAppendRow ch.1 keep.child keep.pipes window before after (noExec _)).trans
        (congrArg (Option.map (appendSelected · e)) rec.projection)
      refine ⟨i,q',appendSelected run e,joint,b,req,weights,loaded,rfl,
        ⟨idx,observed,rec.started⟩,act',out',
        ⟨fun _ => after,fun _ => group.mpr (uncut.mpr before)⟩,origin_snoc.mpr origin,?_⟩
      simpa only [runqLaunch,appendSelected,rec.started] using launch
    | some edges =>
      have same := projection_after_delivery ch.1 child' (by rw [keep.pipes]) (by rw [keep.pipes]) window before
      have later : deadlinePrefix run.tid (attemptEdges (history (h ++ [e])) q') = some edges := by
        rw [window,cut _ child (.inl ⟨t,found,alive,engine⟩),before]
      refine ⟨i,q',run,joint,b,req,weights,loaded,rfl,
        ⟨idx,same.trans rec.projection,rec.started⟩,act',out',⟨fun awake => ?_,fun open_ => ?_⟩,
        origin_snoc.mpr origin,launch⟩
      · have open_ := uncut.mp (group.mp awake)
        rw [before] at open_
        contradiction
      · rw [later] at open_
        contradiction
  · intro tid t child found alive engine dead
    obtain ⟨old,row,work,image,group,kept⟩ := wasEngine tid t child found alive engine
    obtain ⟨ctx,phase⟩ := held.parked tid old child row work image (fun ok => dead (group.mpr ok))
    exact kept (fun ok => dead (group.mpr ok)) ctx phase
  · intro i q' run joint rec b req weights loaded origin launch
    have ch' := rec.channels
    obtain ⟨q,prior,keep⟩ := oldAt rec.attempt (by rw [ch'.1]; rfl)
    have ch : q.child = some run.tid ∧ q.pipes[0]? = some run.source ∧ q.pipes[1]? = some run.sink := by
      rw [← keep.child,← keep.pipes]
      exact ch'
    have runNe : run.tid ≠ pid1 := by
      have lo := ((inv.endpoint.refined.attempts.processes i q prior).child run.tid ch.1).1
      intro eq; rw [eq] at lo; exact Nat.lt_irrefl 1 lo
    cases ended : q.finishAt with
    | some n =>
      have fin' : q'.finishAt = some n := by
        rcases keep.finish with same | ⟨was,_⟩
        · exact same.trans ended
        · rw [ended] at was
          cases was
      have edges : attemptEdges (history (h ++ [e])) q' = attemptEdges (history (h ++ [e])) q := by
        simp only [attemptEdges,fin',ended,keep.beginAt]
      have proj : childProjection (history h) q = some run :=
        (projection_closed (e := e) ended ((windows.lt i q prior).2 n ended)).symm.trans
          ((projection_same keep.child keep.pipes edges).symm.trans rec.projection)
      obtain ⟨past,solo,walk,_⟩ := held.walk ⟨prior,proj,rec.started⟩ (origin_snoc.mp origin) launch
      refine ⟨past,solo,walk,fun here => ?_⟩
      have shut := (backAct prior keep rec.attempt here.1).1
      rw [fin'] at shut
      cases shut
    | none =>
      have window := window_keep (e := e) ended (keep.finish.imp (fun same => same.trans ended) (fun p => p.2))
        keep.beginAt (windows.lt i q prior).1
      have backCur (here : Current (h ++ [e]) i q' run.tid) : Current h i q run.tid := by
        obtain ⟨act,out,uncut⟩ := here
        refine ⟨(backAct prior keep rec.attempt act).2.2,outBack _ out,?_⟩
        cases was : deadlinePrefix run.tid (attemptEdges (history h) q) with
        | none => rfl
        | some c =>
          rw [window,cut_append [e] was] at uncut
          cases uncut
      have execAt : WindowExec h run.tid := by
        obtain ⟨x,mem,hit⟩ := exec_mem_of_projection' rec.projection rec.started
        rw [window] at mem
        rcases List.mem_append.mp mem with early | last
        · exact ⟨i,q,x,prior,(windows.win.open_iff _ _ prior).mp ended,ch.1,early,hit⟩
        · obtain rfl := List.mem_singleton.mp last
          rw [noExec] at hit
          cases hit
      cases before : deadlinePrefix run.tid (attemptEdges (history h) q) with
      | some edges =>
        have same := projection_after_delivery ch.1 ch'.1 (by rw [keep.pipes]) (by rw [keep.pipes]) window before
        have old : Recorded h i q run joint := ⟨prior,same.symm.trans rec.projection,rec.started⟩
        exact (walkAfterDelivery held old ch.1 ch'.1 (by rw [keep.pipes]) (by rw [keep.pipes]) window before
          rec.attempt origin launch).2
      | none =>
        have after : deadlinePrefix run.tid (attemptEdges (history (h ++ [e])) q') = none := by
          rw [window,cut _ runNe (.inr execAt),before]
        have appendEq := uncutAppendRow ch.1 keep.child keep.pipes window before after (noExec _)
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
            | true =>
              exact (cur ⟨(windows.win.open_iff _ _ prior).mp ended,selected _ oldLaunch.2.1.child.1 picked,before⟩).elim
          have same : appendSelected old e = old := by simp [appendSelected,skip]
          rw [same]
          exact ⟨past,solo,p,fun here => (cur (backCur here)).elim⟩

/-- The projection at PID 1's kill of a live engine: the cut is the whole old window, which
already holds the exec, so the projected run is unchanged. -/
theorem projection_at_kill {tr tr' : Trace} {q q' : Attempt} {tid : Tid} {e : Edge}
    (child : q.child = some tid) (child' : q'.child = q.child) (pipes : q'.pipes = q.pipes)
    (span : attemptEdges tr' q' = attemptEdges tr q ++ [e])
    (old : deadlinePrefix tid (attemptEdges tr q) = none)
    (next : deadlinePrefix tid (attemptEdges tr' q') = some (attemptEdges tr q))
    (exec : ∃ x ∈ attemptEdges tr q, executed x tid = true) :
    childProjection tr' q' = childProjection tr q := by
  have _ := span
  unfold childProjection
  rw [child',pipes]
  simp only [child,Option.bind_eq_bind,Option.bind_some,next,old,Option.getD_none,Option.getD_some]
  cases q.pipes[0]? <;> simp only [Option.bind_none,Option.bind_some]
  cases q.pipes[1]? <;> simp only [Option.bind_none,Option.bind_some]
  obtain ⟨x,mem,hit⟩ := exec
  cases rest : (attemptEdges tr q).dropWhile (fun x => !executed x tid) with
  | nil =>
    have whole : (attemptEdges tr q).takeWhile (fun x => !executed x tid) ++
        (attemptEdges tr q).dropWhile (fun x => !executed x tid) = attemptEdges tr q :=
      List.takeWhile_append_dropWhile
    rw [rest,List.append_nil] at whole
    rw [← whole] at mem
    have all := List.all_eq_true.mp (List.all_takeWhile (p := fun x => !executed x tid)
      (l := attemptEdges tr q)) x mem
    simp [hit] at all
  | cons y ys => rfl

/-- `retainedRowsStepWith` where the edge may also cut a live engine's window: PID 1's accepted
kill of the engine records a fatal status (`¬ Unkilled`) and makes the old window the cut, so the
engine's record keeps its run and is no longer current. -/
theorem retainedRowsStepKill {h : List Edge} {e : Edge} {w}
    (inv : Invariant installed h e.before w) (held : EngineReplay h e.before)
    (rows : Rows (monAt installed h) (observe installed (monAt installed h) e))
    (outBack : ∀ tid, outstandingChild (h ++ [e]) = some tid → outstandingChild h = some tid)
    (liveAct : ∀ tid t i, tid ≠ pid1 → e.after.external.task? tid = some t → t.exitWork = none →
      childExecutable e.after tid = some 4 → (monAt installed h).active = some i →
      (observe installed (monAt installed h) e).active = some i)
    (liveOut : ∀ tid t, tid ≠ pid1 → e.after.external.task? tid = some t → t.exitWork = none →
      childExecutable e.after tid = some 4 → outstandingChild h = some tid → outstandingChild (h ++ [e]) = some tid)
    (cut : ∀ {tid i q}, tid ≠ pid1 → (monAt installed h).attempts[i]? = some q →
      (monAt installed h).active = some i → q.child = some tid →
      let window := attemptEdges (history h) q
      deadlinePrefix tid window = none → (∃ x ∈ window, executed x tid = true) →
      (deadlinePrefix tid (window ++ [e]) = none ∧ (childLive tid e.before = true → Unkilled e.after tid)) ∨
      (deadlinePrefix tid (window ++ [e]) = some window ∧ ¬ Unkilled e.after tid))
    (noExec : ∀ tid, executed e tid = false)
    (wasEngine : ∀ tid t, tid ≠ pid1 → e.after.external.task? tid = some t → t.exitWork = none →
      childExecutable e.after tid = some 4 → ∃ old, e.before.external.task? tid = some old ∧
        old.exitWork = none ∧ childExecutable e.before tid = some 4 ∧
        (Unkilled e.after tid → Unkilled e.before tid) ∧
        (¬ Unkilled e.after tid → ∃ ctx', t.phase = .parked ctx'))
    (selected : ∀ (tid : Tid), 1 < tid.val → ChildSink.selected tid e = true → outstandingChild h = some tid)
    (advance : ∀ {i q run joint b req weights loaded past solo}, Recorded h i q run joint → Current h i q run.tid →
      deadlinePrefix run.tid (attemptEdges (history h) q ++ [e]) = none →
      runqLaunch gateElf b req weights run loaded →
      ProjectionPrefix run joint loaded run.steps past solo → NextSource run past e.before solo →
      ∃ past' next, ProjectionPrefix (appendSelected run e) joint loaded (appendSelected run e).steps past' next ∧
        NextSource (appendSelected run e) past' e.after next) :
    EngineReplay (h ++ [e]) e.after := by
  have windows := Launch.strictWindowInv_monAt installed h (fun k hk => Launch.send82Quiet_of_invariant inv k (Nat.le_of_lt hk))
  obtain ⟨attEq,actEq⟩ := monAt_snoc h e
  have pos : (monAt installed h).pos = h.length := windows.win.pos_eq
  have keepAt {i : Nat} {q : Attempt} (prior : (monAt installed h).attempts[i]? = some q) :
      ∃ q', (monAt installed (h ++ [e])).attempts[i]? = some q' ∧ RowKeep h.length q q' := by
    obtain ⟨q',found,keep⟩ := rows.2.2.1 i q prior
    exact ⟨q',attEq ▸ found,pos ▸ keep⟩
  have oldAt {i : Nat} {q' : Attempt} (idx : (monAt installed (h ++ [e])).attempts[i]? = some q') (child : q'.child.isSome = true) :
      ∃ q, (monAt installed h).attempts[i]? = some q ∧ RowKeep h.length q q' := by
    cases prior : (monAt installed h).attempts[i]? with
    | none =>
      have none := rows.2.2.2 i q' prior (attEq ▸ idx)
      rw [none] at child
      cases child
    | some q =>
      obtain ⟨q'',found,keep⟩ := keepAt prior
      rw [idx] at found
      cases found
      exact ⟨q,rfl,keep⟩
  /- An active index after the edge names an open row, so its old row was open and active. -/
  have backAct {i : Nat} {q q' : Attempt} (prior : (monAt installed h).attempts[i]? = some q) (keep : RowKeep h.length q q')
      (idx : (monAt installed (h ++ [e])).attempts[i]? = some q')
      (now : (monAt installed (h ++ [e])).active = some i) :
      q'.finishAt = none ∧ q.finishAt = none ∧ (monAt installed h).active = some i := by
    have open' := rows.2.1 i q' (actEq ▸ now) (attEq ▸ idx)
    have open_ : q.finishAt = none := by
      rcases keep.finish with same | ⟨was,_⟩
      · exact same.symm.trans open'
      · exact was
    exact ⟨open',open_,(windows.win.open_iff _ _ prior).mp open_⟩
  refine ⟨?_,?_,?_⟩
  · intro tid t child found alive engine
    obtain ⟨old,row,work,image,wasUnk,_⟩ := wasEngine tid t child found alive engine
    obtain ⟨i,q,run,joint,b,req,weights,loaded,who,rec,chosen,out,uncut,origin,launch⟩ :=
      held.locate tid old child row work image
    cases who
    have act' : (monAt installed (h ++ [e])).active = some i :=
      actEq.trans (liveAct run.tid t i child found alive engine chosen)
    have out' := liveOut run.tid t child found alive engine out
    have live := (windows.win.open_iff _ _ rec.attempt).mpr chosen
    obtain ⟨q',idx,keep⟩ := keepAt rec.attempt
    have open' := (backAct rec.attempt keep idx act').1
    have window := window_keep (e := e) live (.inl open') keep.beginAt (windows.lt i q rec.attempt).1
    have ch := rec.channels
    have child' : q'.child = some run.tid := keep.child.trans ch.1
    cases before : deadlinePrefix run.tid (attemptEdges (history h) q) with
    | none =>
      have early := exec_mem_of_projection' rec.projection rec.started
      rcases cut child rec.attempt chosen ch.1 before early with ⟨next,keepLive⟩ | ⟨next,dead⟩
      · have after : deadlinePrefix run.tid (attemptEdges (history (h ++ [e])) q') = none := by
          rw [window,next]
        have observed := (uncutAppendRow ch.1 keep.child keep.pipes window before after (noExec _)).trans
          (congrArg (Option.map (appendSelected · e)) rec.projection)
        refine ⟨i,q',appendSelected run e,joint,b,req,weights,loaded,rfl,
          ⟨idx,observed,rec.started⟩,act',out',
          ⟨fun _ => after,fun _ => keepLive (by
            simpa only [childLive, Unkilled, row, Option.any_some, work, Option.isNone_none, Bool.true_and]
              using uncut.mpr before)⟩,origin_snoc.mpr origin,?_⟩
        simpa only [runqLaunch,appendSelected,rec.started] using launch
      · have after : deadlinePrefix run.tid (attemptEdges (history (h ++ [e])) q') =
            some (attemptEdges (history h) q) := by
          rw [window,next]
        have same := projection_at_kill ch.1 keep.child keep.pipes window before after early
        refine ⟨i,q',run,joint,b,req,weights,loaded,rfl,
          ⟨idx,same.trans rec.projection,rec.started⟩,act',out',
          ⟨fun awake => (dead awake).elim,fun open_ => by rw [after] at open_; cases open_⟩,
          origin_snoc.mpr origin,launch⟩
    | some edges =>
      have same := projection_after_delivery ch.1 child' (by rw [keep.pipes]) (by rw [keep.pipes]) window before
      have later : deadlinePrefix run.tid (attemptEdges (history (h ++ [e])) q') = some edges := by
        rw [window,cut_append [e] before]
      refine ⟨i,q',run,joint,b,req,weights,loaded,rfl,
        ⟨idx,same.trans rec.projection,rec.started⟩,act',out',⟨fun awake => ?_,fun open_ => ?_⟩,
        origin_snoc.mpr origin,launch⟩
      · have open_ := uncut.mp (wasUnk awake)
        rw [before] at open_
        contradiction
      · rw [later] at open_
        contradiction
  · intro tid t child found alive engine dead
    obtain ⟨_,_,_,_,_,park⟩ := wasEngine tid t child found alive engine
    exact park dead
  · intro i q' run joint rec b req weights loaded origin launch
    have ch' := rec.channels
    obtain ⟨q,prior,keep⟩ := oldAt rec.attempt (by rw [ch'.1]; rfl)
    have ch : q.child = some run.tid ∧ q.pipes[0]? = some run.source ∧ q.pipes[1]? = some run.sink := by
      rw [← keep.child,← keep.pipes]
      exact ch'
    have runNe : run.tid ≠ pid1 := by
      have lo := ((inv.endpoint.refined.attempts.processes i q prior).child run.tid ch.1).1
      intro eq; rw [eq] at lo; exact Nat.lt_irrefl 1 lo
    cases ended : q.finishAt with
    | some n =>
      have fin' : q'.finishAt = some n := by
        rcases keep.finish with same | ⟨was,_⟩
        · exact same.trans ended
        · rw [ended] at was
          cases was
      have edges : attemptEdges (history (h ++ [e])) q' = attemptEdges (history (h ++ [e])) q := by
        simp only [attemptEdges,fin',ended,keep.beginAt]
      have proj : childProjection (history h) q = some run :=
        (projection_closed (e := e) ended ((windows.lt i q prior).2 n ended)).symm.trans
          ((projection_same keep.child keep.pipes edges).symm.trans rec.projection)
      obtain ⟨past,solo,walk,_⟩ := held.walk ⟨prior,proj,rec.started⟩ (origin_snoc.mp origin) launch
      refine ⟨past,solo,walk,fun here => ?_⟩
      have shut := (backAct prior keep rec.attempt here.1).1
      rw [fin'] at shut
      cases shut
    | none =>
      have window := window_keep (e := e) ended (keep.finish.imp (fun same => same.trans ended) (fun p => p.2))
        keep.beginAt (windows.lt i q prior).1
      have backCur (here : Current (h ++ [e]) i q' run.tid) : Current h i q run.tid := by
        obtain ⟨act,out,uncut⟩ := here
        refine ⟨(backAct prior keep rec.attempt act).2.2,outBack _ out,?_⟩
        cases was : deadlinePrefix run.tid (attemptEdges (history h) q) with
        | none => rfl
        | some c =>
          rw [window,cut_append [e] was] at uncut
          cases uncut
      have early : ∃ x ∈ attemptEdges (history h) q, executed x run.tid = true := by
        obtain ⟨x,mem,hit⟩ := exec_mem_of_projection' rec.projection rec.started
        rw [window] at mem
        rcases List.mem_append.mp mem with early | last
        · exact ⟨x,early,hit⟩
        · obtain rfl := List.mem_singleton.mp last
          rw [noExec] at hit
          cases hit
      cases before : deadlinePrefix run.tid (attemptEdges (history h) q) with
      | some edges =>
        have same := projection_after_delivery ch.1 ch'.1 (by rw [keep.pipes]) (by rw [keep.pipes]) window before
        have old : Recorded h i q run joint := ⟨prior,same.symm.trans rec.projection,rec.started⟩
        exact (walkAfterDelivery held old ch.1 ch'.1 (by rw [keep.pipes]) (by rw [keep.pipes]) window before
          rec.attempt origin launch).2
      | none =>
        rcases cut runNe prior ((windows.win.open_iff _ _ prior).mp ended) ch.1 before early with
          ⟨next,_⟩ | ⟨next,_⟩
        · have after : deadlinePrefix run.tid (attemptEdges (history (h ++ [e])) q') = none := by
            rw [window,next]
          have appendEq := uncutAppendRow ch.1 keep.child keep.pipes window before after (noExec _)
          obtain ⟨old,proj,same⟩ := Option.map_eq_some_iff.mp (appendEq.symm.trans rec.projection)
          subst run
          have oldRow : Recorded h i q old joint := ⟨prior,proj,rec.started⟩
          have oldLaunch : runqLaunch gateElf b req weights old loaded := by
            simpa only [runqLaunch,appendSelected,oldRow.started] using launch
          obtain ⟨past,solo,p,source⟩ := held.walk oldRow (origin_snoc.mp origin) oldLaunch
          by_cases cur : Current h i q old.tid
          · obtain ⟨past',next',walk,post⟩ := advance oldRow cur next oldLaunch p (source cur)
            exact ⟨past',next',walk,fun _ => post⟩
          · have skip : ChildSink.selected old.tid e = false := by
              cases picked : ChildSink.selected old.tid e with
              | false => rfl
              | true =>
                exact (cur ⟨(windows.win.open_iff _ _ prior).mp ended,selected _ oldLaunch.2.1.child.1 picked,before⟩).elim
            have same : appendSelected old e = old := by simp [appendSelected,skip]
            rw [same]
            exact ⟨past,solo,p,fun here => (cur (backCur here)).elim⟩
        · have after : deadlinePrefix run.tid (attemptEdges (history (h ++ [e])) q') =
              some (attemptEdges (history h) q) := by
            rw [window,next]
          have same := projection_at_kill ch.1 keep.child keep.pipes window before after early
          have old : Recorded h i q run joint := ⟨prior,same.symm.trans rec.projection,rec.started⟩
          obtain ⟨past,solo,p,_⟩ := held.walk old (origin_snoc.mp origin) launch
          refine ⟨past,solo,p,fun here => ?_⟩
          have uncut := here.2.2
          rw [after] at uncut
          cases uncut

end ProvableZdr.Gate.Proof.Extra.EngineReplay
