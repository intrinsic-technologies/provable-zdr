import ProvableZdr.Gate.Proof.Successor
import ProvableZdr.Gate.Contracts.Attempt.Private

/-! # The attempt history across a monitor edit that keeps what it reads

`AttemptRefinement` reads an attempt only through its window (`beginAt`, `finishAt`), its pipes,
its child, its output and drain flag, and the three fields of `AttemptProcesses` (`setupFailed`,
`parentFailed`, `kill`). An edit that keeps these (`Kept`) is invisible to it: the monitor flags
`killSleep`, `cleanupNeeded`, `inputClosed`, `t`, `releaseSleep` and the rest may change freely.
`attempts_kept` is `Successor.attempts_quiet_syscall` with the attempts updated by such an edit
instead of equal. -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

/-- `y` agrees with `x` on every field the attempt history reads. -/
structure Kept (y x : Attempt) : Prop where
  beginAt : y.beginAt = x.beginAt
  finishAt : y.finishAt = x.finishAt
  pipes : y.pipes = x.pipes
  child : y.child = x.child
  output : y.output = x.output
  drained : y.drained = x.drained
  setupFailed : y.setupFailed = x.setupFailed
  parentFailed : y.parentFailed = x.parentFailed
  kill : y.kill = x.kill

namespace Kept
variable {y x : Attempt}

theorem refl (x : Attempt) : Kept x x := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem edges (k : Kept y x) (tr : Trace) : attemptEdges tr y = attemptEdges tr x := by
  simp only [attemptEdges, k.beginAt, k.finishAt]

theorem projection (k : Kept y x) (tr : Trace) : childProjection tr y = childProjection tr x := by
  simp only [childProjection, k.child, k.pipes, k.edges tr]

theorem reader (k : Kept y x) {tr : Trace} {sink : PipeId} {r : OpenFileId}
    (old : OutputReader tr x sink r) : OutputReader tr y sink r :=
  ⟨by rw [k.edges tr]; exact old.birth⟩

theorem reads (k : Kept y x) (tr : Trace) (r : OpenFileId) (sink : PipeId) :
    drainReads tr y r sink = drainReads tr x r sink := by
  simp only [drainReads, k.edges tr]

theorem drain (k : Kept y x) {tr : Trace} {run : ChildRun} {r : OpenFileId}
    (old : AttemptDrain tr x run r) : AttemptDrain tr y run r := by
  obtain ⟨origin, resumed, after, chain, output, eof⟩ := old
  refine ⟨k.reader origin, ?_, ?_, ?_, ?_, ?_⟩
  · rw [k.edges tr]; exact resumed
  · rw [k.reads tr, k.edges tr]; exact after
  · rw [k.reads tr, k.edges tr]; exact chain
  · rw [k.reads tr, k.output]; exact output
  · rw [k.reads tr, k.drained]; exact eof

theorem before (k : Kept y x) {tr : Trace} {tid : Tid} {z : Edge} :
    beforeChild tr y tid z ↔ beforeChild tr x tid z := by
  simp only [beforeChild, k.edges tr]

theorem processes (k : Kept y x) {es : List Edge} (old : AttemptProcesses es x) :
    AttemptProcesses es y := by
  obtain ⟨child, prepare, fork, kill⟩ := old
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [k.child]; exact child
  · rw [k.setupFailed, k.child]; exact prepare
  · rw [k.parentFailed, k.setupFailed, k.child]; exact fork
  · rw [k.kill, k.child]; exact kill

end Kept

open Lean in
local macro "succ%" n:ident : term =>
  pure (mkIdent (mkPrivateNameCore `ProvableZdr.Gate.Proof.Successor
    (`ProvableZdr.Gate.Proof.Successor ++ n.getId)))

/-- An entry of the edited attempts is an edit of the old entry, or the old entry itself. -/
theorem modify_lookup {xs : Array Attempt} {i j : Nat} {f : Attempt → Attempt} {y : Attempt}
    (kept : ∀ x, Kept (f x) x) (found : (xs.modify i f)[j]? = some y) :
    ∃ x, xs[j]? = some x ∧ Kept y x := by
  rw [Array.getElem?_modify] at found
  split at found
  · cases old : xs[j]? with
    | none => rw [old] at found; cases found
    | some x =>
      rw [old] at found
      cases found
      exact ⟨x, rfl, kept x⟩
  · exact ⟨y, found, Kept.refl y⟩

/-- Appending a quiet PID-1 call that edits the attempts by a `Kept` edit preserves every
attempt's reader, drain, pre-wait history and process provenance. -/
theorem attempts_kept {m : Model} {a b : Trace} {e : Edge} {i : Nat} {f : Attempt → Attempt}
    (src : AttemptRefinement m a) (edges : b.edges = a.edges ++ [e])
    (attempts : (monitor m b).attempts = (monitor m a).attempts.modify i f)
    (kept : ∀ x, Kept (f x) x)
    (noFork : ∀ c, e.call = some c → c.tid = pid1 → c.nr ≠ 57)
    (noKill : ∀ c, e.call = some c → c.tid = pid1 → c.nr ≠ 62)
    (noRead : ∀ r sink, sinkRead? r sink e = none)
    (noExec : ∀ tid : Tid, 1 < tid.val → executed e tid = false)
    (parent : ∀ tid : Tid, 1 < tid.val → childSelected tid e = false)
    (events : e.events = [])
    (tasks : ∀ tid : Tid, 1 < tid.val → e.after.external.task? tid = e.before.external.task? tid)
    (procs : ∀ tid : Tid, 1 < tid.val →
      e.after.external.process? tid.toProcessId = e.before.external.process? tid.toProcessId) :
    AttemptRefinement m b := by
  have win (q : Attempt) :
      attemptEdges b q = attemptEdges a q ∨ attemptEdges b q = attemptEdges a q ++ [e] := by
    unfold attemptEdges
    rw [edges]
    exact (succ% window_append) a.edges e (q.beginAt+1) q.finishAt
  have child {j : Nat} {q : Attempt} {tid : Tid} (pos : (monitor m a).attempts[j]? = some q)
      (t : q.child = some tid) : 1 < tid.val :=
    ((src.processes j q pos).child tid t).1
  have cut (es : List Edge) (tid : Tid) (lo : 1 < tid.val) :=
    (succ% deadline_quiet) es tid noKill events (tasks tid lo) (procs tid lo)
  -- The four facts for every old attempt, over the extended trace.
  have readerOld : ∀ (j : Nat) (q : Attempt), (monitor m a).attempts[j]? = some q → ∀ sink, q.pipes[1]? = some sink →
      ∃ r, OutputReader b q sink r := by
    intro j q pos sink atSink
    obtain ⟨r, origin⟩ := src.reader j q pos sink atSink
    rcases win q with stable | more
    · exact ⟨r, ⟨by simpa only [stable] using origin.birth⟩⟩
    · exact ⟨r, (succ% reader_more) more origin⟩
  have drainOld : ∀ (j : Nat) (q : Attempt), (monitor m a).attempts[j]? = some q → ∀ run,
      childProjection b q = some run → ∃ r, AttemptDrain b q run r := by
    intro j q oldPos run pr
    rcases win q with stable | more
    · obtain ⟨r, d⟩ := src.drain j q oldPos run (by simpa only [childProjection, stable] using pr)
      exact ⟨r, ⟨by simpa only [stable] using d.origin.birth⟩,
        by simpa only [stable] using d.resumedRead,
        by simpa only [drainReads, stable] using d.readsAfterWait,
        by simpa only [drainReads, stable] using d.chain,
        by simpa only [drainReads, stable] using d.output,
        by simpa only [drainReads, stable] using d.eof⟩
    · cases t : q.child with
      | none => simp [childProjection, t] at pr
      | some tid =>
        obtain ⟨proj, _, _⟩ := (succ% window_child) more t (parent tid (child oldPos t))
          (noExec tid (child oldPos t)) (cut _ tid (child oldPos t))
        obtain ⟨r, d⟩ := src.drain j q oldPos run (proj ▸ pr)
        exact ⟨r, (succ% drain_more) d more (noRead _ _)⟩
  have waitOld : ∀ (j : Nat) (q : Attempt), (monitor m a).attempts[j]? = some q → q.drained = true → ∀ run,
      childProjection b q = some run → ∃ r, OutputReader b q run.sink r ∧
        ∀ z, beforeChild b q run.tid z → z.actor = some pid1 → BeforeWait z run.sink r := by
    intro j q oldPos drained run pr
    rcases win q with stable | more
    · obtain ⟨r, origin, turns⟩ := src.beforeWaitDrained j q oldPos drained run
        (by simpa only [childProjection, stable] using pr)
      exact ⟨r, ⟨by simpa only [stable] using origin.birth⟩,
        by simpa only [beforeChild, stable] using turns⟩
    · cases t : q.child with
      | none => simp [childProjection, t] at pr
      | some tid =>
        obtain ⟨proj, runTid, past⟩ := (succ% window_child) more t (parent tid (child oldPos t))
          (noExec tid (child oldPos t)) (cut _ tid (child oldPos t))
        obtain ⟨r, origin, turns⟩ := src.beforeWaitDrained j q oldPos drained run (proj ▸ pr)
        refine ⟨r, (succ% reader_more) more origin, ?_⟩
        intro z member actor
        rw [runTid run pr] at member
        exact turns z ((runTid run pr).symm ▸ past z member) actor
  have processesOld : ∀ (j : Nat) (q : Attempt), (monitor m a).attempts[j]? = some q →
      AttemptProcesses (attemptEdges b q) q := by
    intro j q oldPos
    have prior := src.processes j q oldPos
    rcases win q with stable | more
    · exact stable ▸ prior
    · rw [more]; exact (succ% processes_snoc) prior noFork
  -- Every new attempt is a kept edit of an old one.
  have lookup {j : Nat} {y : Attempt} (pos : (monitor m b).attempts[j]? = some y) :
      ∃ x, (monitor m a).attempts[j]? = some x ∧ Kept y x :=
    modify_lookup kept (attempts ▸ pos)
  constructor
  · intro j y pos sink atSink
    obtain ⟨x, old, k⟩ := lookup pos
    obtain ⟨r, origin⟩ := readerOld j x old sink (k.pipes ▸ atSink)
    exact ⟨r, k.reader origin⟩
  · intro j y pos run pr
    obtain ⟨x, old, k⟩ := lookup pos
    obtain ⟨r, d⟩ := drainOld j x old run (k.projection b ▸ pr)
    exact ⟨r, k.drain d⟩
  · intro j y pos drained run pr
    obtain ⟨x, old, k⟩ := lookup pos
    obtain ⟨r, origin, turns⟩ := waitOld j x old (k.drained ▸ drained) run (k.projection b ▸ pr)
    exact ⟨r, k.reader origin, fun z member actor => turns z (k.before.mp member) actor⟩
  · intro j y pos
    obtain ⟨x, old, k⟩ := lookup pos
    rw [k.edges b]
    exact k.processes (processesOld j x old)

/-- A call that is not a `read` with a non-negative result adds nothing to a sink's reads. -/
theorem sinkRead_none {e : Edge} {c : Call} (call : e.call = some c)
    (none_ : c.nr ≠ 0 ∨ ∀ n, c.result = some n → n < 0) (r : OpenFileId) (sink : PipeId) :
    sinkRead? r sink e = none := by
  rcases none_ with other | failed
  · exact Successor.sinkRead_none_of_nr (fun c' seen _ => by
      rw [call] at seen; cases seen; exact other) r sink
  · simp only [sinkRead?, call, Option.bind_eq_bind, Option.bind_some]
    cases res : c.result with
    | none =>
      simp [returnedBytes, res, guard, bind, Option.bind, failure, Alternative.failure]
      repeat' split
      all_goals (try dsimp only); (repeat' split)
      all_goals rfl
    | some n =>
      have neg := failed n res
      simp [returnedBytes, res, guard, bind, Option.bind, failure, Alternative.failure,
        Int.not_le.mpr neg]
      repeat' split
      all_goals (try dsimp only); (repeat' split)
      all_goals rfl

/-- The monitor flags that the attempt history does not read. -/
theorem kept_killSleep : ∀ x : Attempt, Kept {x with killSleep := true} x :=
  fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem kept_cleanupNeeded : ∀ x : Attempt, Kept {x with cleanupNeeded := true} x :=
  fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem kept_id : ∀ x : Attempt, Kept (id x) x := fun x => Kept.refl x

/-- A step of PID 1 neither execs a child nor selects one. -/
theorem pid1_call_quiet {e : Edge} {c : Call} (call : e.call = some c) (tid : c.tid = pid1)
    (other : Tid) (lo : 1 < other.val) :
    executed e other = false ∧ childSelected other e = false := by
  have ne : pid1 ≠ other := by
    intro same; rw [← same] at lo; exact absurd lo (by decide)
  unfold Edge.call at call
  cases decision : e.decision with
  | reply answers =>
    rw [decision] at call
    simp only [bind, Option.bind] at call
    cases cur : e.before.external.current with
    | none => simp [cur] at call
    | some t =>
      have who : t = pid1 := by
        simp only [cur] at call
        cases pend : e.before.external.pendingSyscall? t with
        | none => simp [pend] at call
        | some p =>
          simp only [pend, pure, Option.some.injEq] at call
          rw [← tid, ← call]
      subst who
      constructor
      · simp [executed, decision, cur, ne]
      · simp [childSelected, decision, cur, ne]
  | resume t answers =>
    rw [decision] at call
    simp only [bind, Option.bind] at call
    have who : t = pid1 := by
      cases task : e.before.external.task? t with
      | none => simp [task] at call
      | some k =>
        simp only [task] at call
        cases ph : k.phase <;> simp [ph, pure] at call
        rw [← tid, ← call]
    subst who
    constructor
    · simp [executed, decision]
    · simp [childSelected, decision, ne]
  | _ => rw [decision] at call; simp at call

/-- The attempt history after a PID-1 call that is neither `fork` nor `kill` nor a `read` with
data, emits no event, keeps every other task and process row, and edits the attempts by a `Kept`
edit. -/
theorem attempts_of_call {h : List Edge} {e : Edge} {c : Call} {i : Nat} {f : Attempt → Attempt}
    (src : AttemptRefinement installed (history h)) (call : e.call = some c) (tid : c.tid = pid1)
    (noFork : c.nr ≠ 57) (noKill : c.nr ≠ 62) (reads : c.nr ≠ 0 ∨ ∀ n, c.result = some n → n < 0)
    (events : e.events = [])
    (tasks : ∀ t, t ≠ pid1 → e.after.external.task? t = e.before.external.task? t)
    (groups : ∀ pid, pid ≠ .namespaceInit →
      e.after.external.process? pid = e.before.external.process? pid)
    (attempts : (monAt installed (h ++ [e])).attempts = (monAt installed h).attempts.modify i f)
    (kept : ∀ x, Kept (f x) x) : AttemptRefinement installed (history (h ++ [e])) := by
  have other (t : Tid) (lo : 1 < t.val) : t ≠ pid1 := by
    intro same; rw [same] at lo; exact absurd lo (by decide)
  refine attempts_kept (e := e) src rfl attempts kept ?_ ?_ (sinkRead_none call reads)
    (fun t lo => (pid1_call_quiet call tid t lo).1) (fun t lo => (pid1_call_quiet call tid t lo).2)
    events (fun t lo => tasks t (other t lo)) (fun t lo => groups _ ?_)
  · intro c' seen _; rw [call] at seen; cases seen; exact noFork
  · intro c' seen _; rw [call] at seen; cases seen; exact noKill
  · intro same
    have : t.val = 1 := congrArg ProcessId.val same
    omega

end ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch
