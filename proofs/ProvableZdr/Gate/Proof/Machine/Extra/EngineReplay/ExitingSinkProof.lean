import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Schedule
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Recent
import ProvableZdr.Gate.Proof.Machine.Extra.ChildExecChannels
import ProvableZdr.Gate.Proof.Machine.Extra.ChildExecProjection
import ProvableZdr.Gate.Proof.Launch.AttemptStepHistory
import ProvableZdr.Gate.Proof.Launch.AttemptMonitorHistory
import ProvableZdr.Gate.Contracts.Cleanup.History
import ProvableZdr.Gate.Contracts.Attempt.Private
import ProvableZdr.Gate.TraceProofs.ProjectionDomain

/-!
# The sink of a current engine since its last selected edge

`exiting_sink` is the revised `ExitingSink`: at an accepted schedule of a current engine in exit
work, the sink still holds the bytes left by the engine's last selected edge (or by its exec).

The observer's steps are the selected edges after the exec, so the claim is a frame for the
unselected edges after the last selected one. Such an edge has no actor (network, timer, reap,
notification: `actorless_sink`), or its actor is PID 1: the reached task domain has only PID 1 and
the outstanding child, and a turn of the child is selected. The PID-1 turn is the explicit
premise `ParentTurnKeepsSink`, a hypothesis of `exiting_sink`.
-/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs

/-- Premise (the prefix form of `ReadBeforeWait`): a PID-1 pipe frame for rows
0/1/2/3/42, the history-prefix form of `GateContract.preservesChildSink`. A PID-1 turn
keeps the bytes of the active attempt's sink while that attempt's child is outstanding and still
has a task after the turn. PID 1 reads the sink only after its collecting `wait4` (the monitor
rejects an earlier pipe read with a result). It closes its read end only in `Request::cleanup`,
after a `wait4` has returned, and a `wait4` of a quiet PID 1 (`Endpoint.pid1Quiet`) returns only
with the reap, which removes the child's task. -/
def ParentTurnKeepsSink : Prop := ∀ {h s w d u es v i q tid sink}, Invariant installed h s w →
    SourceFacts h s → Engine.step P s d = .next u es →
    Invariant installed (h ++ [⟨s,d,u,es⟩]) u v → (Edge.mk s d u es).actor = some pid1 →
    (monAt installed h).active = some i → (monAt installed h).attempts[i]? = some q →
    q.child = some tid → q.pipes[1]? = some sink → outstandingChild h = some tid →
    (∃ t, u.external.task? tid = some t) →
    Llama2c.pipeBytes u sink = Llama2c.pipeBytes s sink

/-- `ParentTurnKeepsSink` with the source facts of the turn's target as one more hypothesis, the
form a consumer inside the single induction can supply (`ParentTurnKeepsSinkSrc`,
statement for statement). -/
def ParentTurnKeepsSinkSrc : Prop := ∀ {h s w d u es v i q tid sink}, Invariant installed h s w →
    SourceFacts h s → Engine.step P s d = .next u es →
    Invariant installed (h ++ [⟨s,d,u,es⟩]) u v → SourceFacts (h ++ [⟨s,d,u,es⟩]) u →
    (Edge.mk s d u es).actor = some pid1 →
    (monAt installed h).active = some i → (monAt installed h).attempts[i]? = some q →
    q.child = some tid → q.pipes[1]? = some sink → outstandingChild h = some tid →
    (∃ t, u.external.task? tid = some t) →
    Llama2c.pipeBytes u sink = Llama2c.pipeBytes s sink

/-- A child outstanding after edges with no completed PID-1 fork was outstanding before them. -/
private theorem outstanding_back {t : Tid} : ∀ (ys pre : List Edge),
    outstandingChild (pre ++ ys) = some t →
    (∀ y ∈ ys, ∀ c n, y.call = some c → c.tid = pid1 → c.nr = 57 → c.result = some n → False) →
    outstandingChild pre = some t := by
  intro ys
  induction ys with
  | nil => intro pre out _; simpa using out
  | cons y ys ih =>
    intro pre out safe
    have next := ih (pre ++ [y]) (by simpa [List.append_assoc] using out)
      (fun z mem => safe z (List.mem_cons_of_mem _ mem))
    rw [outstandingChild_snoc] at next
    exact (privconst% ProvableZdr.Gate.Proof.ChildLifetime ProvableZdr.Gate.Proof.childAfter_kept) next
      (fun c n call who nr res => (safe y List.mem_cons_self c n call who nr res).elim)

/-- The walk behind `last_selected`: `cur` is the last picked edge so far (or the first edge) and
`mid` are the unpicked edges after it. -/
private theorem last_selected_from (pick : Edge → Bool) (sink : PipeId) : ∀ (xs done mid : List Edge)
    (cur : Edge), (∀ x ∈ mid, pick x = false) →
    ∃ pre last post, done ++ cur :: (mid ++ xs) = pre ++ last :: post ∧ (∀ x ∈ post, pick x = false) ∧
      sinkAtEnd sink (Llama2c.pipeBytes cur.after sink) (xs.filter pick) =
        Llama2c.pipeBytes last.after sink := by
  intro xs
  induction xs with
  | nil => intro done mid cur skipped; exact ⟨done,cur,mid,by simp,skipped,rfl⟩
  | cons a xs ih =>
    intro done mid cur skipped
    cases picked : pick a
    · obtain ⟨pre,last,post,cut,rest,value⟩ := ih done (mid ++ [a]) cur (by
        intro x mem
        rcases List.mem_append.mp mem with old | new
        · exact skipped x old
        · rw [List.mem_singleton.mp new]; exact picked)
      refine ⟨pre,last,post,?_,rest,?_⟩
      · rw [← cut]; simp
      · simpa [List.filter_cons,picked] using value
    · obtain ⟨pre,last,post,cut,rest,value⟩ := ih (done ++ cur :: mid) [] a (by simp)
      refine ⟨pre,last,post,?_,rest,?_⟩
      · rw [← cut]; simp
      · rw [List.filter_cons_of_pos picked,sinkAtEnd_cons]; exact value

/-- The observer's sink is the one after the last picked edge, or after the first edge if no later
edge is picked. No edge after that one is picked. -/
private theorem last_selected (pick : Edge → Bool) (sink : PipeId) (first : Edge) (xs : List Edge) :
    ∃ pre last post, first :: xs = pre ++ last :: post ∧ (∀ x ∈ post, pick x = false) ∧
      sinkAtEnd sink (Llama2c.pipeBytes first.after sink) (xs.filter pick) =
        Llama2c.pipeBytes last.after sink := by
  simpa using last_selected_from pick sink xs [] [] first (by simp)

/-- An unselected edge after the fork of a current attempt keeps the attempt's sink, as long as the
child still has a task at the end of the history. -/
private theorem skipped_keeps (keeps : ParentTurnKeepsSinkSrc) {h : List Edge} {j : KernelState} {w} {i : Nat} {q : Attempt} {tid : Tid}
    {sink : PipeId} {t} (inv : Invariant installed h j w)
    (src : SourceFacts h j) (row : (monAt installed h).attempts[i]? = some q)
    (out : outstandingChild h = some tid) (sinkAt : q.pipes[1]? = some sink)
    (found : j.external.task? tid = some t)
    {base prior suffix : List Edge} {f : Edge} {c : Call}
    (whole : h = base ++ (prior ++ f :: suffix)) (baseLen : base.length = q.beginAt + 1)
    (window : attemptEdges (history h) q = prior ++ f :: suffix)
    (call : f.call = some c) (who : c.tid = pid1) (nr : c.nr = 57)
    (result : c.result = some (Int.ofNat tid.val)) (positive : 0 < tid.val)
    {S1 S2 : List Edge} {x : Edge} (cut : suffix = S1 ++ x :: S2)
    (skipped : ChildSink.selected tid x = false) :
    Llama2c.pipeBytes x.after sink = Llama2c.pipeBytes x.before sink := by
  have valid : (monAt installed (history h).edges).valid = true := inv.endpoint.monitor
  have quiet : ∀ k < (history h).edges.length,
      Launch.Send82Quiet (monAt installed ((history h).edges.take k)) :=
    fun k hk => Launch.send82Quiet_of_invariant inv k (Nat.le_of_lt hk)
  obtain ⟨_,_,_,noFork,activeAt,_,pipesAt⟩ :=
    Launch.attempt_fork_window installed (history h) valid quiet row window call who nr result positive
  obtain ⟨front,frontDef⟩ : ∃ front, front = base ++ prior ++ [f] ++ S1 := ⟨_,rfl⟩
  have split : h = front ++ x :: S2 := by rw [whole,cut,frontDef]; simp
  have frontLen : front.length = q.beginAt + 1 + prior.length + 1 + S1.length := by
    rw [frontDef]; simp [baseLen]; omega
  have pos : h[front.length]? = some x := by rw [split]; simp
  have taken : h.take front.length = front := by rw [split]; simp
  have dropped : h.drop front.length = x :: S2 := by rw [split]; simp
  have mem : x ∈ h := by rw [split]; simp
  have step := reached_edge_step inv.reached mem
  have later : ∀ y ∈ x :: S2, ∀ c n, y.call = some c → c.tid = pid1 → c.nr = 57 →
      c.result = some n → False :=
    fun y inside => noFork y (by rw [cut]; exact List.mem_append_right _ inside)
  have outAt : outstandingChild front = some tid :=
    outstanding_back (x :: S2) front (by rw [← split]; exact out) later
  obtain ⟨v,invAt⟩ := inv.prefix front.length x pos
  rw [taken] at invAt
  cases actor : x.actor with
  | none => exact actorless_sink x sink actor step
  | some a =>
    rcases ProvableZdr.Gate.Proof.Frame.actor_of_lifetime invAt outAt step actor with parent | own
    · subst parent
      have held := (src.past split).1
      have past : History.EarlierAt Held front := by
        intro pre y rest at_
        exact src.past (tail := rest ++ x :: S2) (by rw [split,at_]; simp)
      have srcAt : SourceFacts front x.before := ⟨held.1,held.2,past⟩
      have whole' : Invariant installed (front ++ x :: S2) j w := by rw [← split]; exact inv
      obtain ⟨v',after⟩ := ProvableZdr.Gate.Proof.Cleanup.archived_edge_successor whole'
      have atIdx : h.take (q.beginAt + 1 + prior.length + 1 + S1.length) = front := by
        rw [← frontLen]; exact taken
      have activeI : (monAt installed front).active = some i := by
        have got := (activeAt (prior.length + 1 + S1.length) (by rw [cut]; simp <;> omega)).1
        have idx : q.beginAt + 1 + (prior.length + 1 + S1.length) =
            q.beginAt + 1 + prior.length + 1 + S1.length := by omega
        rw [idx] at got
        change (monAt installed (h.take _)).active = some i at got
        rwa [atIdx] at got
      obtain ⟨qk,rowK,pipesK,childK⟩ := pipesAt S1.length (by rw [cut]; simp)
      change (monAt installed (h.take _)).attempts[i]? = some qk at rowK
      rw [atIdx] at rowK
      have alive : ∃ t, x.after.external.task? tid = some t := by
        cases gone : x.after.external.task? tid with
        | some t => exact ⟨t,rfl⟩
        | none =>
          have absent := inv.endpoint.refined.lifetime.gone tid front.length x out pos
            (by rw [taken]; exact outAt) gone
            (fun y inside c n call who nr res =>
              (later y (by rw [dropped] at inside; exact inside) c n call who nr res).elim)
          rw [found] at absent
          contradiction
      have srcAfter : SourceFacts (front ++ [x]) x.after := by
        cases S2 with
        | nil =>
          have r : Reached installed (front ++ [x]) j := split ▸ inv.reached
          have eq := (ProvableZdr.Gate.Proof.Cleanup.reached_last_source (e := x) r).2
          rw [split, eq] at src
          exact src
        | cons y rest =>
          have whole2 : h = (front ++ [x]) ++ y :: rest := by rw [split]; simp
          have heldY := (src.past whole2).1
          have pastY : History.EarlierAt Held (front ++ [x]) := by
            intro pre z tl at_
            exact src.past (tail := tl ++ y :: rest) (by rw [whole2, at_]; simp)
          obtain ⟨vy, snap⟩ := inv.prefix (front ++ [x]).length y (by rw [whole2]; simp)
          have atNext : Invariant installed (front ++ [x]) y.before vy := by
            simpa only [whole2, List.take_left] using snap
          have eq := (ProvableZdr.Gate.Proof.Cleanup.reached_last_source (e := x) atNext.reached).2
          exact eq ▸ (⟨heldY.1, heldY.2, pastY⟩ : SourceFacts (front ++ [x]) y.before)
      obtain ⟨s,d,u,es⟩ := x
      exact keeps (s := s) (d := d) (u := u) (es := es) invAt srcAt step after srcAfter actor
        activeI rowK childK (by rw [pipesK]; exact sinkAt) outAt alive
    · subst own
      have picked := own_actor_selected x _ actor
      rw [skipped] at picked
      contradiction

/-- While the task of the current attempt is present, the sink still holds the bytes left
by its last selected edge, or by its exec when the projection has no later edge. -/
private theorem current_record_sink_src (keeps : ParentTurnKeepsSinkSrc) : ∀ {h j w i q run joint t}, Invariant installed h j w → SourceFacts h j →
    Recorded h i q run joint → Current h i q run.tid →
    j.external.task? run.tid = some t →
    sinkAtEnd run.sink (Llama2c.pipeBytes joint run.sink) run.steps = Llama2c.pipeBytes j run.sink := by
  intro h j w i q run joint t inv src record cur found
  obtain ⟨child,input,output⟩ := record.channels
  have valid : (monAt installed (history h).edges).valid = true := inv.endpoint.monitor
  have quiet : ∀ k < (history h).edges.length,
      Launch.Send82Quiet (monAt installed ((history h).edges.take k)) :=
    fun k hk => Launch.send82Quiet_of_invariant inv k (Nat.le_of_lt hk)
  have windows := Launch.strictWindowInv_monAt installed h quiet
  have open_ : q.finishAt = none := (windows.win.open_iff _ _ record.attempt).mpr cur.1
  have begun : q.beginAt < h.length :=
    (Launch.attempt_birth_and_active installed (history h).edges valid quiet record.attempt).1
  have proj := record.projection
  have uncut := cur.2.2
  unfold childProjection at proj
  simp only [child,input,output,Option.bind_eq_bind,Option.bind_some,uncut,Option.getD_none] at proj
  have windowCut := (List.takeWhile_append_dropWhile
    (p := fun x => !executed x run.tid) (l := attemptEdges (history h) q)).symm
  have head := List.head?_dropWhile_not (fun x => !executed x run.tid) (attemptEdges (history h) q)
  generalize (attemptEdges (history h) q).takeWhile (fun x => !executed x run.tid) = early at windowCut
  generalize (attemptEdges (history h) q).dropWhile (fun x => !executed x run.tid) = xs
    at proj windowCut head
  cases xs with
  | nil => simp [guard] at proj; contradiction
  | cons exec tail =>
    simp only [Option.pure_def,Option.some.injEq] at proj
    have startAt : some exec.after = run.jointStart := congrArg ChildRun.jointStart proj
    have steps := congrArg ChildRun.steps proj
    change tail.filter (ChildSink.selected run.tid) = run.steps at steps
    have jointEq : exec.after = joint := Option.some.inj (startAt.trans record.started)
    have hit : executed exec run.tid = true := by simpa using head
    have notEmpty : attemptEdges (history h) q ≠ [] := by rw [windowCut]; simp
    have empty := Launch.attempt_begin_no_child installed (history h) valid quiet record.attempt notEmpty
    change outstandingChild _ = none at empty
    have whole : h.take (q.beginAt+1) ++ attemptEdges (history h) q = h := by
      simp only [attemptEdges,open_,Option.getD_none]
      rw [List.take_of_length_le (l := h) (i := h.length + 1) (by omega)]
      exact List.take_append_drop _ _
    have baseEq : ((history h).edges.take ((q.finishAt.getD (history h).edges.length) + 1)).take (q.beginAt+1) =
        h.take (q.beginAt+1) := by
      simp only [open_,Option.getD_none]
      rw [List.take_of_length_le (l := h) (i := h.length + 1) (by omega)]
    rw [baseEq] at empty
    obtain ⟨base,baseDef⟩ : ∃ base, base = h.take (q.beginAt+1) := ⟨_,rfl⟩
    rw [← baseDef] at whole empty
    have baseLen : base.length = q.beginAt + 1 := by rw [baseDef,List.length_take]; omega
    obtain ⟨pre0,pre0Def⟩ : ∃ pre0, pre0 = base ++ early := ⟨_,rfl⟩
    have hsplit : h = pre0 ++ exec :: tail := by
      have eq := whole.symm
      rw [windowCut] at eq
      rw [pre0Def,List.append_assoc]
      exact eq
    have posE : h[pre0.length]? = some exec := by rw [hsplit]; simp
    have takenE : h.take pre0.length = pre0 := by rw [hsplit]; simp
    obtain ⟨vE,invE⟩ := inv.prefix pre0.length exec posE
    rw [takenE] at invE
    have heldE := (src.past hsplit).1
    have stepE := reached_edge_step inv.reached (show exec ∈ h by rw [hsplit]; simp)
    obtain ⟨s0,d0,u0,es0⟩ := exec
    cases d0 with
    | reply answers =>
      obtain ⟨pre,f,tail',p,cut,birth,live,_⟩ :=
        ChildTrack.channels_at_exec invE heldE.1 heldE.2.childTrack hit stepE
      obtain ⟨prior,_,earlyAt⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildExecProjection
        ProvableZdr.Gate.Proof.Extra.ChildTrack.fork_after_start) (pre0Def.symm.trans cut) empty live
      obtain ⟨_,positive,⟨args,called⟩,_⟩ := birth
      have window : attemptEdges (history h) q =
          prior ++ f :: (tail' ++ ⟨s0,.reply answers,u0,es0⟩ :: tail) := by
        rw [windowCut,earlyAt]; simp
      have whole' : h = base ++ (prior ++ f :: (tail' ++ ⟨s0,.reply answers,u0,es0⟩ :: tail)) := by
        rw [← window]; exact whole.symm
      obtain ⟨preL,last,post,cutL,skippedAll,value⟩ :=
        last_selected (ChildSink.selected run.tid) run.sink ⟨s0,.reply answers,u0,es0⟩ tail
      have atLast : sinkAtEnd run.sink (Llama2c.pipeBytes joint run.sink) run.steps =
          Llama2c.pipeBytes last.after run.sink := by
        rw [← steps,← jointEq]; exact value
      rw [atLast]
      obtain ⟨frontL,frontLDef⟩ : ∃ frontL, frontL = pre0 ++ preL := ⟨_,rfl⟩
      have hfull : h = (frontL ++ [last]) ++ post := by rw [hsplit,cutL,frontLDef]; simp
      have reached : Reached installed ((frontL ++ [last]) ++ post) j := by rw [← hfull]; exact inv.reached
      refine (ProvableZdr.Gate.Proof.Cleanup.reached_observation_across
        (fun s => Llama2c.pipeBytes s run.sink) reached ?_).symm
      intro x inside
      obtain ⟨S1,S2,postCut⟩ := List.append_of_mem inside
      refine skipped_keeps keeps inv src record.attempt cur.2.1 output found whole' baseLen window called rfl
        rfl rfl (by omega) (S1 := tail' ++ preL ++ [last] ++ S1) (S2 := S2) ?_ (skippedAll x inside)
      rw [cutL,postCut]; simp
    | _ => simp [executed,Id.run] at hit

/-- While the task of the current attempt is present, the sink still holds the bytes left
by its last selected edge, or by its exec when the projection has no later edge. -/
theorem current_record_sink (keeps : ParentTurnKeepsSink) : ∀ {h j w i q run joint t}, Invariant installed h j w → SourceFacts h j →
    Recorded h i q run joint → Current h i q run.tid →
    j.external.task? run.tid = some t →
    sinkAtEnd run.sink (Llama2c.pipeBytes joint run.sink) run.steps = Llama2c.pipeBytes j run.sink :=
  current_record_sink_src (fun inv src step after _ => keeps inv src step after)

/-- An accepted schedule of an exiting engine sees its last observed output. -/
theorem exiting_sink (keeps : ParentTurnKeepsSink) : ∀ {h j w i q run joint t work u es}, Invariant installed h j w → SourceFacts h j →
    Recorded h i q run joint → Current h i q run.tid →
    j.external.task? run.tid = some t → t.phase = .exiting work →
    Engine.step P j (.schedule run.tid) = .next u es →
    sinkAtEnd run.sink (Llama2c.pipeBytes joint run.sink) run.steps = Llama2c.pipeBytes j run.sink :=
  fun inv src record cur found _ _ => current_record_sink keeps inv src record cur found

end ProvableZdr.Gate.Proof.Extra.EngineReplay
