import ProvableZdr.Gate.TraceProofs.ProjectionWalk
import LinuxUserProofs.VM.Launch
import ProvableZdr.Gate.Contracts.Attempt.Private
import ProvableZdr.Gate.LinuxLemmas.SpecSafety
import ProvableZdr.Gate.LinuxLemmas.Loader

namespace ProvableZdr.Gate.FrameProofs
open ProvableZdr.Spec ProvableZdr.Spec.Gate
open LinuxUser LinuxUserProofs ProvableZdr.Gate.Proof

/-- Gate process facts hold on both sides of each accepted projected decision. -/
def NoChildNotification (e : Edge) : Prop :=
  e.before.external.notifyingChild = none ∧ e.after.external.notifyingChild = none

/-- The standalone prefix consists of the pieces actually matched to the selected joint
edges, starting at the loader. In particular a silent user instruction still has a solo edge. -/
inductive MatchedPrefix (tid : Tid) (left right : PipeId) (loaded : KernelState) :
    List Edge → List Edge → KernelState → Prop where
  | start : MatchedPrefix tid left right loaded [] [] loaded
  | snoc {chosen past s e piece u} (before : MatchedPrefix tid left right loaded chosen past s)
      (clear : NoChildNotification e)
      (selected : ChildSink.selected tid e = true)
      (actual : Engine.step P e.before e.decision = .next e.after e.events)
      (matched : EdgeMatch tid left right (past.flatMap Edge.events) e s piece u) :
      MatchedPrefix tid left right loaded (chosen ++ [e]) (past ++ piece) u

theorem MatchedPrefix.admitted {tid left right loaded chosen past s}
    (history : MatchedPrefix tid left right loaded chosen past s) : AdmittedEdges loaded past s := by
  induction history with
  | start => rfl
  | snoc _ _ _ _ m ih =>
    exact (privconst% ProvableZdr.Gate.TraceProofs.DecisionReplay ProvableZdr.Gate.FrameProofs.append_edges) ih m.admitted

private theorem MatchedPrefix.attach {tid left right loaded chosen past s}
    (history : MatchedPrefix tid left right loaded chosen past s) {jj ss}
    (tail : ReplayAlignment tid left right (chosen.flatMap Edge.events) (past.flatMap Edge.events) jj ss) :
    ReplayAlignment tid left right [] [] (chosen ++ jj) (past ++ ss) := by
  induction history generalizing jj ss with
  | start => simpa using tail
  | snoc _ _ selected actual m ih =>
    simpa [List.append_assoc] using
      ih (m.attach (jointTail := jj) (soloTail := ss) selected actual (by simpa [List.flatMap_append] using tail))

theorem MatchedPrefix.aligned {tid left right loaded chosen past s}
    (history : MatchedPrefix tid left right loaded chosen past s) :
    ReplayAlignment tid left right [] [] chosen past := by
  simpa using history.attach (.done _ _)

/-- A matching piece can contain silent installations followed by at most one eventful edge. -/
private theorem EdgeMatch.ends {tid left right seen e s piece u}
    (m : EdgeMatch tid left right seen e s piece u) : NoEventsAfterExit piece := by
  induction m with
  | paired => exact ⟨fun _ => rfl, trivial⟩
  | schedule | terminal => trivial
  | install _ _ _ ih => exact ⟨nofun, ih⟩

private theorem ends_append_live {past piece : List Edge}
    (live : ∀ e ∈ past, Ladder.exitStatus? e.events = none) (ends : NoEventsAfterExit piece) :
    NoEventsAfterExit (past ++ piece) := by
  induction past with
  | nil => exact ends
  | cons e es ih =>
    exact ⟨by simp [live e List.mem_cons_self], ih (fun x h => live x (List.mem_cons_of_mem _ h))⟩

/-- While a gate exit is delayed, a task still owns the matching exit work. -/
def PendingWork (tid : Tid) (j : KernelState) (status : ExitStatus) : Prop :=
  ((j.external.task? tid).bind (fun t => t.exitWork.map (·.status))) = some status

/-- Unlike a process status retained after retirement, pending work permits a later
selected cleanup, release or schedule of the same task. -/
inductive WorkLedger (tid : Tid) (joint solo : List Edge) : Prop where
  | equal (events : joint.flatMap Edge.events = solo.flatMap Edge.events)
  | ahead {last status} (ran : RanEngine tid joint) (atLast : joint.getLast? = some last)
      (paid : solo.flatMap Edge.events = joint.flatMap Edge.events ++ [.exit tid.toProcessId status])
      (unseen : ∀ code, .exit tid.toProcessId code ∉ joint.flatMap Edge.events)
      (work : PendingWork tid last.after status)

theorem WorkLedger.toExitLedger {tid joint solo} (h : WorkLedger tid joint solo) : ExitLedger tid joint solo := by
  cases h with
  | equal events => exact .equal events
  | ahead ran atLast paid unseen work => exact .ahead ran atLast paid unseen (.inl work)

/-- Possible event differences on a step before the standalone program has published an exit. -/
inductive LiveStepEvents (tid : Tid) (chosen : List Edge) (e : Edge) (piece : List Edge) : Prop where
  | equal (events : piece.flatMap Edge.events = e.events)
  | early (status : ExitStatus) (events : piece.flatMap Edge.events = e.events ++ [.exit tid.toProcessId status])
      (ran : RanEngine tid (chosen ++ [e])) (unseen : ∀ code, .exit tid.toProcessId code ∉ e.events)
      (committed : PendingWork tid e.after status)

/-- Retain each matched decision plus its sink and exit observations at the last selected
edge. A parent turn after this edge may already have drained the joint pipe. -/
structure ProjectionPrefix (run : ChildRun) (joint loaded : KernelState)
    (chosen past : List Edge) (s : KernelState) : Prop where
  history : MatchedPrefix run.tid run.sink soloPorts.sink loaded chosen past s
  sink : sinkAtEnd run.sink (Llama2c.pipeBytes joint run.sink) chosen = Llama2c.pipeBytes s soloPorts.sink
  ledger : WorkLedger run.tid chosen past
  ends : NoEventsAfterExit past

theorem ProjectionPrefix.start {run joint loaded}
    (sink : Llama2c.pipeBytes joint run.sink = Llama2c.pipeBytes loaded soloPorts.sink) :
    ProjectionPrefix run joint loaded [] [] loaded := ⟨.start, sink, .equal rfl, trivial⟩

theorem ProjectionPrefix.advance {run joint loaded chosen past s e piece u}
    (p : ProjectionPrefix run joint loaded chosen past s)
    (live : ∀ x ∈ past, Ladder.exitStatus? x.events = none)
    (clear : NoChildNotification e)
    (selected : ChildSink.selected run.tid e = true)
    (actual : Engine.step P e.before e.decision = .next e.after e.events)
    (m : EdgeMatch run.tid run.sink soloPorts.sink (past.flatMap Edge.events) e s piece u)
    (output : Llama2c.pipeBytes e.after run.sink = Llama2c.pipeBytes u soloPorts.sink)
    (events : LiveStepEvents run.tid chosen e piece) :
    ProjectionPrefix run joint loaded (chosen ++ [e]) (past ++ piece) u := by
  have eq := p.ledger.toExitLedger.live live
  refine ⟨p.history.snoc clear selected actual m, by simpa [sinkAtEnd] using output, ?_, ends_append_live live m.ends⟩
  cases events with
  | equal log => exact .equal (by simp [List.flatMap_append, eq, log])
  | early status log ran unseen committed =>
    refine .ahead ran (by simp) (by simp [List.flatMap_append, eq, log, List.append_assoc]) ?_ committed
    intro code hits
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at hits
    rcases hits with before | now
    · rw [eq] at before
      obtain ⟨x, hx, present⟩ := List.mem_flatMap.mp before
      exact nomatch List.findSome?_eq_none_iff.mp (live x hx) (.exit run.tid.toProcessId code) present
    · exact unseen code now

/-- A silent selection of the child can be skipped when both joint pipe observations
agree with the current solo pipe. This also covers selection for staged exit work. -/
def SilentChildSchedule (run : ChildRun) (edge : Edge) (s : KernelState) : Prop :=
  edge.decision = .schedule run.tid ∧ edge.events = [] ∧
    Llama2c.pipeBytes edge.before run.sink = Llama2c.pipeBytes s soloPorts.sink ∧
    Llama2c.pipeBytes edge.after run.sink = Llama2c.pipeBytes s soloPorts.sink

theorem ProjectionPrefix.advanceSchedule {run joint loaded chosen past s e}
    (p : ProjectionPrefix run joint loaded chosen past s)
    (live : ∀ x ∈ past, Ladder.exitStatus? x.events = none) (clear : NoChildNotification e)
    (selected : ChildSink.selected run.tid e = true)
    (actual : Engine.step P e.before e.decision = .next e.after e.events)
    (schedule : SilentChildSchedule run e s) :
    ProjectionPrefix run joint loaded (chosen ++ [e]) past s := by
  obtain ⟨decision, silent, before, after⟩ := schedule
  simpa using p.advance live clear selected actual
    (.schedule s decision silent (before.trans after.symm)) after (.equal silent.symm)

/-- At a selected exit stage, the task's status agrees with the group status if cleanup
consults it. Gate boots publish directly when the last thread retires. -/
structure PendingExitStep (run : ChildRun) (last e : Edge) (status : ExitStatus) : Prop where
  sink : Llama2c.pipeBytes e.before run.sink = Llama2c.pipeBytes last.after run.sink
  site : ChildTerminal e.before e.decision run.tid run.sink status
  work : ∀ t w, e.before.external.task? run.tid = some t → t.phase = .exiting w →
    w.status = status ∧ ((e.before.external.process? t.process).bind (·.groupExit)).getD w.status = status

theorem PendingExitStep.effect {run last e status}
    (p : PendingExitStep run last e status) (clear : NoChildNotification e)
    (selected : ChildSink.selected run.tid e = true)
    (actual : Engine.step P e.before e.decision = .next e.after e.events) :
    Llama2c.pipeBytes e.after run.sink = Llama2c.pipeBytes e.before run.sink ∧
      (e.events = [.exit run.tid.toProcessId status] ∨ e.events = [] ∧ PendingWork run.tid e.after status) := by
  obtain ⟨j, d, u, log⟩ := e
  obtain ⟨_, site, work⟩ := p
  obtain ⟨priorClear, afterClear⟩ := clear
  dsimp only at site work priorClear afterClear selected actual ⊢
  cases site with
  | queued _ waiting _ _ => rw [priorClear] at waiting; contradiction
  | @work t w found phase reply =>
    obtain ⟨rfl, group⟩ := work t w found phase
    change Engine.step P j d = .next u log at actual
    rcases selected_exiting found phase (fun ans eq => (reply ans eq).2.1) selected actual with rfl | ⟨ans, rfl, current⟩
    · obtain ⟨rfl, _, after, pipes⟩ := exit_schedule_frame found phase actual
      exact ⟨by simp [Llama2c.pipeBytes, KernelData.pipe?, pipes], .inr ⟨rfl, by simp [PendingWork, after, Task.exitWork, phase]⟩⟩
    · obtain ⟨_, _, ready⟩ := reply ans rfl
      cases stage : w.stage <;> rw [stage] at ready
      case cleanup =>
        obtain ⟨started, robust, mm⟩ := ready
        rw [cleanup_packet current found phase stage started robust mm] at actual
        split at actual <;> try contradiction
        obtain ⟨rfl, rfl⟩ := Step.Result.next.inj actual
        refine ⟨rfl, .inr ⟨rfl, ?_⟩⟩
        change (((j.external.modifyTask run.tid _).task? run.tid).bind _) = some w.status
        simp only [task?_modifyTask, ite_true, found, Option.map_some, Option.bind_some]
        cases flag : w.pfExiting <;> simp [Task.exitWork, group]
      case release =>
        obtain ⟨tab, reader, file, files⟩ := ready
        obtain ⟨_, rfl, pipe, _, _, after⟩ := release_reply_frame current found phase stage files actual
        refine ⟨by simp [Llama2c.pipeBytes, pipe], .inr ⟨rfl, ?_⟩⟩
        obtain ⟨child, atChild, atWork⟩ := Option.bind_eq_some_iff.mp after
        simp [PendingWork, atChild, atWork]
      case notify =>
        obtain ⟨_, pipes, retired⟩ := retirement_reply_frame current found phase stage ready actual
        refine ⟨by simp [Llama2c.pipeBytes, KernelData.pipe?, pipes], ?_⟩
        rcases retired with done_ | ⟨_, waiting, _⟩
        · exact .inl done_
        · rw [afterClear] at waiting
          contradiction

/-- After a solo publication, each delayed joint step keeps the same paid status until
the retirement edge publishes it. No solo edge is added on either branch. -/
theorem ProjectionPrefix.advancePending {run joint loaded chosen past s last status e}
    (p : ProjectionPrefix run joint loaded chosen past s) (ran : RanEngine run.tid chosen)
    (endAt : chosen.getLast? = some last)
    (paid : past.flatMap Edge.events = chosen.flatMap Edge.events ++ [.exit run.tid.toProcessId status])
    (unseen : ∀ code, .exit run.tid.toProcessId code ∉ chosen.flatMap Edge.events)
    (source : PendingExitStep run last e status) (clear : NoChildNotification e)
    (selected : ChildSink.selected run.tid e = true)
    (actual : Engine.step P e.before e.decision = .next e.after e.events) :
    ProjectionPrefix run joint loaded (chosen ++ [e]) past s := by
  have prior : Event.exit run.tid.toProcessId status ∈ past.flatMap Edge.events := by simp [paid]
  have m := p.history.snoc clear selected actual (.terminal s prior source.site)
  obtain ⟨sink, reported | ⟨silent, committed⟩⟩ := source.effect clear selected actual
  all_goals refine ⟨by simpa using m, ?_, ?_, p.ends⟩
  any_goals simpa [sinkAtEnd, endAt, sink, source.sink] using p.sink
  · exact .equal (by simp [List.flatMap_append, reported, paid])
  · obtain ⟨x, member, executed⟩ := ran
    exact .ahead ⟨x, List.mem_append_left _ member, executed⟩ (by simp)
      (by simp [List.flatMap_append, silent, paid]) (by simpa [List.flatMap_append, silent] using unseen) committed

/-- With a later selected edge, a prior standalone exit must still be outstanding.
The joint lifetime supplies the absence of an earlier publication and the intervening
process and file-table frames for the unpaid joint stages. -/
theorem ProjectionPrefix.advanceExited {run joint loaded chosen past s e}
    (p : ProjectionPrefix run joint loaded chosen past s)
    {code} (seen : Event.exit run.tid.toProcessId code ∈ past.flatMap Edge.events)
    (clear : NoChildNotification e)
    (selected : ChildSink.selected run.tid e = true)
    (actual : Engine.step P e.before e.decision = .next e.after e.events)
    (unpublished : Event.exit run.tid.toProcessId code ∉ chosen.flatMap Edge.events)
    (site : ∀ last status, chosen.getLast? = some last →
      past.flatMap Edge.events = chosen.flatMap Edge.events ++ [.exit run.tid.toProcessId status] →
      PendingWork run.tid last.after status → PendingExitStep run last e status) :
    ProjectionPrefix run joint loaded (chosen ++ [e]) past s := by
  cases p.ledger with
  | equal same => exact (unpublished (same ▸ seen)).elim
  | ahead ran last paid unseen committed =>
    exact p.advancePending ran last paid unseen (site _ _ last paid committed) clear selected actual

theorem ProjectionPrefix.finish {run joint loaded past s} (p : ProjectionPrefix run joint loaded run.steps past s)
    (unfinished : Bool)
    (published : unfinished = false → RanEngine run.tid run.steps →
      ∃ code, .exit run.tid.toProcessId code ∈ run.steps.flatMap Edge.events) :
    Replay run.tid run.sink soloPorts.sink loaded run.steps s unfinished ∧
      sinkAtEnd run.sink (Llama2c.pipeBytes joint run.sink) run.steps = Llama2c.pipeBytes s soloPorts.sink ∧
      (unfinished = false → ∃ ds, (Ladder.trace P loaded ds).events = run.steps.flatMap Edge.events) := by
  have events := (p.ledger.toExitLedger.finish unfinished published).observer
  refine ⟨⟨past, p.history.admitted, p.history.aligned, events⟩, p.sink, ?_⟩
  rintro rfl
  exact completed_events p.history.admitted p.ends events

end ProvableZdr.Gate.FrameProofs
