import ProvableZdr.Gate.Proof.Machine.Quiet.RestSwitch
import ProvableZdr.Gate.Proof.Successor

/-!
`AttemptRefinement` after a quiet scheduling decision or instruction.

`Successor.attempts_quiet_syscall` transports the attempt history across an edge that selects no
child, kills none and keeps every child task. A scheduling decision selects its target and may
park the outgoing task, so the transport is taken attempt by attempt (`attempts_of_transport`):
the reader and the process provenance of every attempt carry, and the drain clauses of an attempt
carry when the edge is not selected for its child, is no exec of it and keeps its deadline cut.

A child with no task before the edge is not the target of an accepted schedule
(`schedule_target`) and is not alive for the deadline cut (`deadline_gone`). What remains is the
drain clauses of the attempts whose child has a task before the edge (`LiveDrains`,
`attempts_schedule`). An instruction has no call either and is selected only for the current
task (`run_current`), so the same holds after it (`attempts_run`).

A reply or a resume for a task other than PID 1 reports a call of that task, which is no `fork`
or `kill` of PID 1 and no read of a sink, so the same holds after it (`attempts_peer`,
`attempts_reply_peer`, `attempts_resume_peer`). `PeerDecision` collects the four decisions that
act for a task other than PID 1.

A scheduling decision for PID 1 and an instruction of PID 1 need no drain clause. No attempt has
PID 1 for its child, and the edge emits no event and keeps the process table and every task's exit
work (`switch_in_exits`, `run_pid1_exits`), so it keeps the deadline cut of every child
(`deadline_kept`, `attempts_exits_kept`, `attempts_schedule_pid1`, `attempts_run_pid1`).
-/

namespace ProvableZdr.Gate.Proof.QuietRest
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs
open ProvableZdr.Gate.Contracts.Attempt (call_reply call_resume ref_task)

-- The window, projection and drain transports of `Proof/Successor.lean` are private there.
local macro "successorFact " n:ident : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `ProvableZdr.Gate.Proof.Successor (`ProvableZdr.Gate.Proof.Successor ++ n.getId)))

/-- The two drain clauses of `AttemptRefinement` for one attempt. -/
def AttemptDrains (tr : Trace) (q : Attempt) : Prop :=
  (∀ run, childProjection tr q = some run → ∃ reader, AttemptDrain tr q run reader) ∧
  (q.drained = true → ∀ run, childProjection tr q = some run →
    ∃ reader, OutputReader tr q run.sink reader ∧
      ∀ z, beforeChild tr q run.tid z → z.actor = some pid1 → BeforeWait z run.sink reader)

/-- `AttemptRefinement` across one more edge that is no `fork` of PID 1 and no read of a sink,
attempt by attempt: the edge is not selected for the attempt's child, is no exec of it and keeps
its deadline cut, or the attempt's drain clauses at the longer trace are given. -/
theorem attempts_of_transport {m : Model} {a b : Trace} {e : Edge} (src : AttemptRefinement m a)
    (edges : b.edges = a.edges ++ [e])
    (attempts : (monitor m b).attempts = (monitor m a).attempts)
    (noFork : ∀ c, e.call = some c → c.tid = pid1 → c.nr ≠ 57)
    (noRead : ∀ r sink, sinkRead? r sink e = none)
    (child : ∀ (i : Nat) q tid, (monitor m a).attempts[i]? = some q → q.child = some tid →
      (childSelected tid e = false ∧ executed e tid = false ∧
        deadlinePrefix tid (attemptEdges a q ++ [e]) = deadlinePrefix tid (attemptEdges a q)) ∨
      AttemptDrains b q) :
    AttemptRefinement m b := by
  have win (q : Attempt) : attemptEdges b q = attemptEdges a q ∨
      attemptEdges b q = attemptEdges a q ++ [e] := by
    unfold attemptEdges
    rw [edges]
    exact (successorFact window_append) a.edges e (q.beginAt+1) q.finishAt
  constructor
  · intro j q pos sink atSink
    obtain ⟨r,origin⟩ := src.reader j q (attempts ▸ pos) sink atSink
    rcases win q with stable | more
    · exact ⟨r,⟨by simpa only [stable] using origin.birth⟩⟩
    · exact ⟨r,(successorFact reader_more) more origin⟩
  · intro j q pos run pr
    have oldPos : (monitor m a).attempts[j]? = some q := attempts ▸ pos
    rcases win q with stable | more
    · obtain ⟨r,d⟩ := src.drain j q oldPos run (by simpa only [childProjection,stable] using pr)
      exact ⟨r,⟨by simpa only [stable] using d.origin.birth⟩,
        by simpa only [stable] using d.resumedRead,
        by simpa only [drainReads,stable] using d.readsAfterWait,
        by simpa only [drainReads,stable] using d.chain,
        by simpa only [drainReads,stable] using d.output,
        by simpa only [drainReads,stable] using d.eof⟩
    · cases t : q.child with
      | none => simp [childProjection,t] at pr
      | some tid =>
        rcases child j q tid oldPos t with ⟨parent, noExec, cut⟩ | given
        · obtain ⟨proj,_,_⟩ := (successorFact window_child) more t parent noExec cut
          obtain ⟨r,d⟩ := src.drain j q oldPos run (proj ▸ pr)
          exact ⟨r,(successorFact drain_more) d more (noRead _ _)⟩
        · exact given.1 run pr
  · intro j q pos drained run pr
    have oldPos : (monitor m a).attempts[j]? = some q := attempts ▸ pos
    rcases win q with stable | more
    · obtain ⟨r,origin,turns⟩ := src.beforeWaitDrained j q oldPos drained run
        (by simpa only [childProjection,stable] using pr)
      exact ⟨r,⟨by simpa only [stable] using origin.birth⟩,
        by simpa only [beforeChild,stable] using turns⟩
    · cases t : q.child with
      | none => simp [childProjection,t] at pr
      | some tid =>
        rcases child j q tid oldPos t with ⟨parent, noExec, cut⟩ | given
        · obtain ⟨proj,runTid,past⟩ := (successorFact window_child) more t parent noExec cut
          obtain ⟨r,origin,turns⟩ := src.beforeWaitDrained j q oldPos drained run (proj ▸ pr)
          refine ⟨r,(successorFact reader_more) more origin,?_⟩
          intro z member actor
          rw [runTid run pr] at member
          exact turns z ((runTid run pr).symm ▸ past z member) actor
        · exact given.2 drained run pr
  · intro j q pos
    have prior := src.processes j q (attempts ▸ pos)
    rcases win q with stable | more
    · exact stable ▸ prior
    · rw [more]; exact (successorFact processes_snoc) prior noFork

/-- An edge whose call is not PID 1's keeps the deadline cut of a child that has no task before
it: the cut splits at a kill call of PID 1 and at the edge that delivers the kill to a child still
alive. -/
theorem deadline_gone {e : Edge} (es : List Edge) (tid : Tid)
    (peer : ∀ c, e.call = some c → c.tid ≠ pid1)
    (gone : e.before.external.task? tid = none) :
    deadlinePrefix tid (es ++ [e]) = deadlinePrefix tid es := by
  unfold deadlinePrefix
  apply (successorFact cut_append) (xs := es) (e := e)
  · change (!e.call.any _) = true
    cases observed : e.call with
    | none => rfl
    | some c => simp [peer c observed]
  · change (!(((e.before.external.task? tid).any (fun t => t.exitWork.isNone) && _) && _)) = true
    rw [gone]
    rfl

/-- An edge with no call and no event keeps the deadline cut of every child when it keeps the
process table and every task's exit work: no kill is delivered on it. -/
theorem deadline_kept {e : Edge} (es : List Edge) (tid : Tid) (call : e.call = none)
    (events : e.events = []) (kept : ExitsKept e.before.external e.after.external) :
    deadlinePrefix tid (es ++ [e]) = deadlinePrefix tid es := by
  unfold deadlinePrefix
  apply (successorFact cut_append) (xs := es) (e := e)
  · change (!e.call.any _) = true
    rw [call]
    rfl
  · obtain ⟨before, d, after, evs⟩ := e
    cases events
    let killed (st : ExitStatus) := match st with
      | .killed sig _ => sig == Signal.SIGKILL
      | _ => false
    have tables : after.external.processes = before.external.processes := kept.processes
    have procs : after.external.process? tid.toProcessId = before.external.process? tid.toProcessId := by
      simp only [KernelData.process?, tables]
    have work : (after.external.task? tid).bind Task.exitWork =
        (before.external.task? tid).bind Task.exitWork := kept.work tid
    have workView (k : KernelData) :
        (k.task? tid).any (fun t => t.exitWork.any (fun x => killed x.status)) =
          ((k.task? tid).bind Task.exitWork).any (fun x => killed x.status) := by
      cases k.task? tid <;> rfl
    change (!(((before.external.task? tid).any (fun t => t.exitWork.isNone) &&
      (before.external.process? tid.toProcessId).any (fun p => p.groupExit.isNone && p.exitStatus.isNone && p.leaderExitStatus.isNone)) &&
      (((after.external.process? tid.toProcessId).any (fun p => p.groupExit.any killed || p.exitStatus.any killed) ||
        (after.external.task? tid).any (fun t => t.exitWork.any (fun x => killed x.status))) || false))) = true
    rw [procs, workView, work]
    cases ht : before.external.task? tid with
    | none => rfl
    | some task =>
      cases hp : before.external.process? tid.toProcessId with
      | none => simp
      | some proc =>
        change (!((task.exitWork.isNone && (proc.groupExit.isNone && proc.exitStatus.isNone && proc.leaderExitStatus.isNone)) &&
          (((proc.groupExit.any killed || proc.exitStatus.any killed) || task.exitWork.any (fun x => killed x.status)) ||
            false))) = true
        cases task.exitWork <;> cases proc.groupExit <;> cases proc.exitStatus <;> simp

/-- A scheduling decision is accepted only for a task of the source. -/
theorem schedule_target {s u : KernelState} {es tid} (mi : MachineInv s)
    (step : Engine.step P s (.schedule tid) = .next u es) :
    ∃ t, s.external.task? tid = some t := by
  obtain ⟨_, procs⟩ := mi.procs
  have step' := step
  simp only [Engine.step, procs.noNotification, Option.isSome_none, Bool.and_false,
    Bool.false_eq_true, ite_false] at step'
  unfold Engine.schedule at step'
  simp only [Id.run] at step'
  cases ref : s.external.taskAt? tid with
  | none => simp [ref] at step'
  | some refTask => exact ⟨refTask.task, Option.get_mem refTask.present⟩

/-- The drain clauses of `AttemptRefinement` at the successor of an edge, for the attempts whose
child has a task before the edge. -/
def LiveDrains (h : List Edge) (e : Edge) : Prop :=
  ∀ (i : Nat) q child, (monAt installed h).attempts[i]? = some q → q.child = some child →
    (e.before.external.task? child).isSome = true → AttemptDrains (history (h ++ [e])) q

/-- An instruction is accepted only for the selected task of the source. -/
theorem run_current {s u : KernelState} {es i} (mi : MachineInv s)
    (step : Engine.step P s (.run i) = .next u es) :
    ∃ t task, s.external.current = some t ∧ s.external.task? t = some task := by
  obtain ⟨_, procs⟩ := mi.procs
  have step' := step
  simp only [Engine.step, procs.noNotification, Option.isSome_none, Bool.and_false,
    Bool.false_eq_true, ite_false] at step'
  cases cur : s.external.current with
  | none => simp [cur] at step'
  | some t =>
    cases ex : s.external.userExecution? t with
    | none => simp [cur, ex] at step'
    | some ref => exact ⟨t, ref.toTaskAt.task, rfl, Option.get_mem ref.present⟩

/-- `AttemptRefinement` after a quiet edge whose call is not PID 1's and that is neither selected
for nor an exec of a child with no task, from the drain clauses of the attempts whose child has a
task before it. -/
theorem attempts_peer {h s w d u es} (inv : Invariant installed h s w)
    (quiet : NoEmission h s d u es)
    (peer : ∀ c, (Edge.mk s d u es).call = some c → c.tid ≠ pid1)
    (absent : ∀ tid, s.external.task? tid = none →
      childSelected tid ⟨s,d,u,es⟩ = false ∧ executed ⟨s,d,u,es⟩ tid = false)
    (live : LiveDrains h ⟨s,d,u,es⟩) :
    AttemptRefinement installed (history (h ++ [⟨s,d,u,es⟩])) := by
  let e := Edge.mk s d u es
  refine attempts_of_transport (e := e) inv.endpoint.refined.attempts rfl ?_ ?_ ?_ ?_
  · change (monAt installed (h ++ [e])).attempts = _
    rw [quiet.2.2.2.2]
  · intro c got who
    exact (peer c got who).elim
  · refine Successor.sinkRead_none_of_nr ?_
    intro c got who
    exact (peer c got who).elim
  · intro i q child pos kid
    cases alive : s.external.task? child with
    | some t =>
      refine .inr (live i q child pos kid ?_)
      change (s.external.task? child).isSome = true
      rw [alive]
      rfl
    | none =>
      obtain ⟨parent, noExec⟩ := absent child alive
      exact .inl ⟨parent, noExec, deadline_gone _ child peer alive⟩

/-- `AttemptRefinement` after a quiet edge with no call that is selected for no absent child,
from the drain clauses of the attempts whose child has a task before it. -/
theorem attempts_callless {h s w d u es} (inv : Invariant installed h s w)
    (quiet : NoEmission h s d u es) (call : (Edge.mk s d u es).call = none)
    (noExec : ∀ tid, executed ⟨s,d,u,es⟩ tid = false)
    (absent : ∀ tid, s.external.task? tid = none → childSelected tid ⟨s,d,u,es⟩ = false)
    (live : LiveDrains h ⟨s,d,u,es⟩) :
    AttemptRefinement installed (history (h ++ [⟨s,d,u,es⟩])) := by
  refine attempts_peer inv quiet ?_ (fun tid gone => ⟨absent tid gone, noExec tid⟩) live
  intro c got
  rw [call] at got
  cases got

/-- `AttemptRefinement` after a quiet scheduling decision, from the drain clauses of the attempts
whose child has a task before it. -/
theorem attempts_schedule {h s w u es tid} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.schedule tid) = .next u es)
    (quiet : NoEmission h s (.schedule tid) u es)
    (live : LiveDrains h ⟨s,.schedule tid,u,es⟩) :
    AttemptRefinement installed (history (h ++ [⟨s,.schedule tid,u,es⟩])) := by
  obtain ⟨target, found⟩ := schedule_target mi step
  refine attempts_callless inv quiet rfl (fun _ => rfl) ?_ live
  intro child gone
  have ne : tid ≠ child := by
    rintro rfl
    rw [found] at gone
    cases gone
  simp [childSelected, ne]

/-- `AttemptRefinement` after a quiet edge of PID 1 with no call and no event that keeps the
process table and every task's exit work: no attempt has PID 1 for its child, and the edge keeps
every child's deadline cut. -/
theorem attempts_exits_kept {h s w d u es} (inv : Invariant installed h s w)
    (quiet : NoEmission h s d u es) (call : (Edge.mk s d u es).call = none)
    (noExec : ∀ tid, executed ⟨s,d,u,es⟩ tid = false)
    (parent : ∀ tid, pid1 ≠ tid → childSelected tid ⟨s,d,u,es⟩ = false)
    (events : es = []) (kept : ExitsKept s.external u.external) :
    AttemptRefinement installed (history (h ++ [⟨s,d,u,es⟩])) := by
  let e := Edge.mk s d u es
  have src := inv.endpoint.refined.attempts
  refine attempts_of_transport (e := e) src rfl ?_ ?_ ?_ ?_
  · change (monAt installed (h ++ [e])).attempts = _
    rw [quiet.2.2.2.2]
  · intro c got
    rw [call] at got
    cases got
  · refine Successor.sinkRead_none_of_nr ?_
    intro c got
    rw [call] at got
    cases got
  · intro i q child pos kid
    have range := ((src.processes i q pos).child child kid).1
    have ne : pid1 ≠ child := by
      rintro rfl
      exact (by decide : ¬ 1 < pid1.val) range
    exact .inl ⟨parent child ne, noExec child, deadline_kept _ child call events kept⟩

/-- `AttemptRefinement` after a quiet scheduling decision for PID 1. -/
theorem attempts_schedule_pid1 {h s w u es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.schedule pid1) = .next u es)
    (quiet : NoEmission h s (.schedule pid1) u es) :
    AttemptRefinement installed (history (h ++ [⟨s,.schedule pid1,u,es⟩])) := by
  obtain ⟨events, kept⟩ := switch_in_exits mi step
  refine attempts_exits_kept inv quiet rfl (fun _ => rfl) ?_ events kept
  intro child ne
  simp [childSelected, ne]

/-- `AttemptRefinement` after a quiet instruction of PID 1. -/
theorem attempts_run_pid1 {h s w u es i} (inv : Invariant installed h s w) (mi : MachineInv s)
    (cur : s.external.current = some pid1) (step : Engine.step P s (.run i) = .next u es)
    (quiet : NoEmission h s (.run i) u es) :
    AttemptRefinement installed (history (h ++ [⟨s,.run i,u,es⟩])) := by
  obtain ⟨events, kept⟩ := run_pid1_exits inv mi cur step
  refine attempts_exits_kept inv quiet rfl (fun _ => rfl) ?_ events kept
  intro child ne
  simp [childSelected, cur, ne]

/-- `AttemptRefinement` after a quiet instruction, from the drain clauses of the attempts whose
child has a task before it. -/
theorem attempts_run {h s w u es i} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.run i) = .next u es) (quiet : NoEmission h s (.run i) u es)
    (live : LiveDrains h ⟨s,.run i,u,es⟩) :
    AttemptRefinement installed (history (h ++ [⟨s,.run i,u,es⟩])) := by
  obtain ⟨t, task, cur, found⟩ := run_current mi step
  refine attempts_callless inv quiet rfl (fun _ => rfl) ?_ live
  intro child gone
  have ne : t ≠ child := by
    rintro rfl
    rw [found] at gone
    cases gone
  simp [childSelected, cur, ne]

/-- The selected task has a row in the task table. -/
theorem current_task {s : KernelState} (mi : MachineInv s) {t : Tid}
    (cur : s.external.current = some t) : ∃ task, s.external.task? t = some task := by
  obtain ⟨_, facts⟩ := mi.procs
  have ok := facts.tasks
  simp only [KernelData.tasksValid, Bool.and_eq_true] at ok
  have present := ok.1.1.1.1
  change s.external.current.all s.external.tasks.contains = true at present
  have occupied : t ∈ s.external.tasks := Std.TreeMap.contains_iff_mem.mp (by
    simpa only [cur, Option.all_some] using present)
  exact Option.isSome_iff_exists.mp (Std.TreeMap.mem_iff_isSome_getElem?.mp occupied)

/-- `AttemptRefinement` after a quiet reply while a task other than PID 1 is selected, from the
drain clauses of the attempts whose child has a task before it. -/
theorem attempts_reply_peer {h s w u es a} (inv : Invariant installed h s w) (mi : MachineInv s)
    (other : s.external.current ≠ some pid1)
    (step : Engine.step P s (.reply a) = .next u es)
    (quiet : NoEmission h s (.reply a) u es) (live : LiveDrains h ⟨s,.reply a,u,es⟩) :
    AttemptRefinement installed (history (h ++ [⟨s,.reply a,u,es⟩])) := by
  obtain ⟨_, facts⟩ := mi.procs
  cases cur : s.external.current with
  | none => simp [Engine.step, cur, facts.noNotification] at step
  | some t =>
    obtain ⟨task, found⟩ := current_task mi cur
    refine attempts_peer inv quiet ?_ ?_ live
    · intro c call who
      obtain ⟨ref, _⟩ := call_reply rfl call
      have sel : s.external.current = some c.tid := (ref_task ref).2.2
      rw [who] at sel
      exact other sel
    · intro tid gone
      have ne : t ≠ tid := by
        rintro rfl
        rw [found] at gone
        cases gone
      constructor
      · simp [childSelected, cur, ne]
      · simp [executed, cur, ne]

/-- `AttemptRefinement` after a quiet resume of a task other than PID 1, from the drain clauses
of the attempts whose child has a task before it. -/
theorem attempts_resume_peer {h s w u es a} {t : Tid} (inv : Invariant installed h s w)
    (mi : MachineInv s) (other : t ≠ pid1)
    (step : Engine.step P s (.resume t a) = .next u es)
    (quiet : NoEmission h s (.resume t a) u es) (live : LiveDrains h ⟨s,.resume t a,u,es⟩) :
    AttemptRefinement installed (history (h ++ [⟨s,.resume t a,u,es⟩])) := by
  obtain ⟨_, _, task, _, _, _, _, found, _⟩ := (KernelFrame.resume mi step).trace
  refine attempts_peer inv quiet ?_ ?_ live
  · intro c call who
    exact other ((call_resume rfl call).1.symm.trans who)
  · intro tid gone
    have ne : t ≠ tid := by
      rintro rfl
      rw [found] at gone
      cases gone
    exact ⟨by simp [childSelected, ne], rfl⟩

/-- The decision acts for a task other than PID 1: it schedules or resumes one, or it is an
instruction or a reply while PID 1 is not selected. -/
def PeerDecision (s : KernelState) : Decision → Prop
  | .schedule tid | .resume tid _ => tid ≠ pid1
  | .run _ | .reply _ => s.external.current ≠ some pid1
  | _ => False

end ProvableZdr.Gate.Proof.QuietRest
