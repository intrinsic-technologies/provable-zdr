import Lean
import ProvableZdr.Gate.Proof.Successor
import ProvableZdr.Gate.Contracts.Wire.PacketKernel

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser LinuxUserPrelude LinuxUserProofs

-- The shared successor module keeps its attempt-window and drain lemmas
-- private. Resolve those same proofs for an edge carrying a stream event.
local macro "fromSuccessor% " n:ident : term => pure <| Lean.mkIdent
  (Lean.mkPrivateNameCore `ProvableZdr.Gate.Proof.Successor (`ProvableZdr.Gate.Proof.Successor ++ n.getId))

private theorem deadline_stream {e : Edge} (es : List Edge) (tid : Tid)
    (noKill : ∀ c, e.call = some c → c.tid = pid1 → c.nr ≠ 62) (events : e.events = [] ∨ ∃ id bs, e.events = [.socketOutput id (.stream bs)])
    (tasks : e.after.external.task? tid = e.before.external.task? tid)
    (procs : e.after.external.process? tid.toProcessId = e.before.external.process? tid.toProcessId) :
    deadlinePrefix tid (es ++ [e]) = deadlinePrefix tid es := by
  unfold deadlinePrefix
  apply (fromSuccessor% cut_append) (xs := es) (e := e)
  · change (!e.call.any _) = true
    cases observed : e.call with
    | none => rfl
    | some c =>
      by_cases parent : c.tid = pid1
      · simp [parent,noKill c observed parent]
      · simp [parent]
  · let killed (st : ExitStatus) := match st with
      | .killed sig _ => sig == Signal.SIGKILL
      | _ => false
    change (!(((e.before.external.task? tid).any (fun t => t.exitWork.isNone) &&
      (e.before.external.process? tid.toProcessId).any (fun p => p.groupExit.isNone && p.exitStatus.isNone && p.leaderExitStatus.isNone)) &&
      (((e.after.external.process? tid.toProcessId).any (fun p => p.groupExit.any killed || p.exitStatus.any killed) ||
        (e.after.external.task? tid).any (fun t => t.exitWork.any (fun x => killed x.status))) || _))) = true
    rw [tasks,procs]
    cases ht : e.before.external.task? tid with
    | none => rfl
    | some task =>
      cases hp : e.before.external.process? tid.toProcessId with
      | none => simp
      | some proc =>
        change (!((task.exitWork.isNone && (proc.groupExit.isNone && proc.exitStatus.isNone && proc.leaderExitStatus.isNone)) &&
          (((proc.groupExit.any killed || proc.exitStatus.any killed) || task.exitWork.any (fun x => killed x.status)) ||
             (e.events.filterMap _).any _))) = true
        rcases events with empty | ⟨id,bs,packet⟩ <;> first | rw [empty] | rw [packet]
        all_goals cases task.exitWork <;> cases proc.groupExit <;> cases proc.exitStatus <;> simp

/-- The observer may update the emitted prefix and mark the current edge as
the end of a REP. On the source trace the attempt still selects the same edges. -/
def PacketAttemptWindows (a b : Trace) : Prop :=
  ∀ (j : Nat) (q : Attempt), (monitor installed b).attempts[j]? = some q →
    ∃ (old : Attempt) (bytes : Option (Frame × ByteArray)) (finished : Option Nat), (monitor installed a).attempts[j]? = some old ∧
      q = {old with emittedReply := bytes, finishAt := finished} ∧ attemptEdges a q = attemptEdges a old

private structure PriorAttempt (tr : Trace) (q : Attempt) : Prop where
  reader : ∀ sink, q.pipes[1]? = some sink → ∃ r, OutputReader tr q sink r
  drain : ∀ run, childProjection tr q = some run → ∃ r, AttemptDrain tr q run r
  beforeWait : q.drained = true → ∀ run, childProjection tr q = some run →
    ∃ r, OutputReader tr q run.sink r ∧ ∀ e, beforeChild tr q run.tid e → e.actor = some pid1 → BeforeWait e run.sink r
  processes : AttemptProcesses (attemptEdges tr q) q

private theorem prior_attempt {a : Trace} (src : AttemptRefinement installed a)
    {j : Nat} {old : Attempt} (prior : (monitor installed a).attempts[j]? = some old)
    (bytes : Option (Frame × ByteArray)) (finished : Option Nat) (released : Bool)
    (win : attemptEdges a {old with emittedReply := bytes, finishAt := finished, releaseSleep := released} =
      attemptEdges a old) :
    PriorAttempt a {old with emittedReply := bytes, finishAt := finished, releaseSleep := released} := by
  let updated := {old with emittedReply := bytes, finishAt := finished, releaseSleep := released}
  change attemptEdges a updated = attemptEdges a old at win
  change PriorAttempt a updated
  have proj : childProjection a updated = childProjection a old := by unfold childProjection; rw [win]
  have rd {sink r} (born : OutputReader a old sink r) : OutputReader a updated sink r :=
    ⟨by rw [win]; exact born.birth⟩
  constructor
  · intro sink atSink
    obtain ⟨r,born⟩ := src.reader j old prior sink atSink
    exact ⟨r,rd born⟩
  · intro run pr
    obtain ⟨r,d⟩ := src.drain j old prior run (proj ▸ pr)
    exact ⟨r,rd d.origin,by simpa only [win] using d.resumedRead,
      by simpa only [drainReads,win] using d.readsAfterWait,by simpa only [drainReads,win] using d.chain,
      by simpa only [drainReads,win] using d.output,by simpa only [drainReads,win] using d.eof⟩
  · intro drained run pr
    obtain ⟨r,born,wait⟩ := src.beforeWaitDrained j old prior drained run (proj ▸ pr)
    exact ⟨r,rd born,by simpa only [beforeChild,win] using wait⟩
  · rw [win]
    have oldProcs := src.processes j old prior
    exact ⟨oldProcs.child,oldProcs.prepareFailed,oldProcs.forkFailed,oldProcs.kill⟩

private theorem attempts_stream {a b : Trace} {e : Edge}
    (edges : b.edges = a.edges ++ [e])
    (priorAt : ∀ (j : Nat) (q : Attempt), (monitor installed b).attempts[j]? = some q → PriorAttempt a q)
    (noFork : ∀ c, e.call = some c → c.tid = pid1 → c.nr ≠ 57)
    (noKill : ∀ c, e.call = some c → c.tid = pid1 → c.nr ≠ 62)
    (noRead : ∀ r sink, sinkRead? r sink e = none)
    (noExec : ∀ tid : Tid, 1 < tid.val → executed e tid = false)
    (parent : ∀ tid : Tid, 1 < tid.val → childSelected tid e = false)
    (events : e.events = [] ∨ ∃ id bs, e.events = [.socketOutput id (.stream bs)]) (tasks : ∀ tid : Tid, 1 < tid.val → e.after.external.task? tid = e.before.external.task? tid)
    (procs : ∀ tid : Tid, 1 < tid.val →
      e.after.external.process? tid.toProcessId = e.before.external.process? tid.toProcessId) :
    AttemptRefinement installed b := by
  have win (q : Attempt) : attemptEdges b q = attemptEdges a q ∨ attemptEdges b q = attemptEdges a q ++ [e] := by
    unfold attemptEdges
    rw [edges]
    exact (fromSuccessor% window_append) a.edges e (q.beginAt+1) q.finishAt
  have child {j : Nat} {q : Attempt} {tid : Tid} (pos : (monitor installed b).attempts[j]? = some q) (t : q.child = some tid) : 1 < tid.val :=
    ((priorAt _ _ pos).processes.child tid t).1
  have cut (es : List Edge) (tid : Tid) (lo : 1 < tid.val) :=
    deadline_stream es tid noKill events (tasks tid lo) (procs tid lo)
  constructor
  · intro j q pos sink atSink
    obtain ⟨r,origin⟩ := (priorAt _ _ pos).reader sink atSink
    rcases win q with stable | more
    · exact ⟨r,⟨by simpa only [stable] using origin.birth⟩⟩
    · exact ⟨r,(fromSuccessor% reader_more) more origin⟩
  · intro j q pos run pr
    rcases win q with stable | more
    · obtain ⟨r,d⟩ := (priorAt _ _ pos).drain run (by simpa only [childProjection,stable] using pr)
      exact ⟨r,⟨by simpa only [stable] using d.origin.birth⟩,
        by simpa only [stable] using d.resumedRead, by simpa only [drainReads,stable] using d.readsAfterWait,
        by simpa only [drainReads,stable] using d.chain, by simpa only [drainReads,stable] using d.output,
        by simpa only [drainReads,stable] using d.eof⟩
    · cases t : q.child with
      | none => simp [childProjection,t] at pr
      | some tid =>
        obtain ⟨proj,_,_⟩ := (fromSuccessor% window_child) more t (parent tid (child pos t)) (noExec tid (child pos t)) (cut _ tid (child pos t))
        obtain ⟨r,d⟩ := (priorAt _ _ pos).drain run (proj ▸ pr)
        exact ⟨r,(fromSuccessor% drain_more) d more (noRead _ _)⟩
  · intro j q pos drained run pr
    rcases win q with stable | more
    · obtain ⟨r,origin,turns⟩ := (priorAt _ _ pos).beforeWait drained run
        (by simpa only [childProjection,stable] using pr)
      exact ⟨r,⟨by simpa only [stable] using origin.birth⟩, by simpa only [beforeChild,stable] using turns⟩
    · cases t : q.child with
      | none => simp [childProjection,t] at pr
      | some tid =>
        obtain ⟨proj,runTid,past⟩ := (fromSuccessor% window_child) more t (parent tid (child pos t)) (noExec tid (child pos t)) (cut _ tid (child pos t))
        obtain ⟨r,origin,turns⟩ := (priorAt _ _ pos).beforeWait drained run (proj ▸ pr)
        refine ⟨r,(fromSuccessor% reader_more) more origin,?_⟩
        intro z member actor
        rw [runTid run pr] at member
        exact turns z ((runTid run pr).symm ▸ past z member) actor
  · intro j q pos
    have prior := (priorAt _ _ pos).processes
    rcases win q with stable | more
    · exact stable ▸ prior
    · rw [more]; exact (fromSuccessor% processes_snoc) prior noFork

/-- A silent write or a stream packet preserves the child history when the monitor
changes only the emitted slice and the attempt finish position. -/
theorem write_attempts_of_windows {h : List Edge} {e : Edge} {c}
    (old : AttemptRefinement installed (history h)) (frame : PacketKernelFacts e.before e.after)
    (call : e.call = some c) (pid : c.tid = pid1) (write : c.nr = 1) (actor : e.actor = some pid1)
    (events : e.events = [] ∨ ∃ id bs, e.events = [.socketOutput id (.stream bs)])
    (windows : PacketAttemptWindows (history h) (history (h ++ [e]))) :
    AttemptRefinement installed (history (h ++ [e])) := by
  have nr (other : Nat) (neq : 1 ≠ other) : ∀ d, e.call = some d → d.tid = pid1 → d.nr ≠ other := by
    intro d same _
    obtain rfl := Option.some.inj (call.symm.trans same)
    exact write ▸ neq
  have noParent (tid : Tid) (lt : 1 < tid.val) : tid ≠ pid1 := by
    intro eq; subst tid; exact (by decide : ¬ 1 < pid1.val) lt
  have priorAt (j : Nat) (q : Attempt) (pos : (monitor installed (history (h ++ [e]))).attempts[j]? = some q) : PriorAttempt (history h) q := by
    obtain ⟨prev,bytes,finished,prior,rfl,win⟩ := windows j q pos
    exact prior_attempt old prior bytes finished prev.releaseSleep win
  apply attempts_stream rfl priorAt (nr _ (by decide)) (nr _ (by decide)) (Successor.sinkRead_none_of_nr (nr _ (by decide)))
  · intro tid lt
    have neq := noParent tid lt
    cases d : e.decision <;> simp [executed,d]
    have cur : e.before.external.current = some pid1 := by simpa [Edge.actor,d] using actor
    simp [cur,Ne.symm neq]
  · intro tid lt
    have neq := noParent tid lt
    cases d : e.decision <;> simp [childSelected,d]
    all_goals simp_all [Edge.actor,d] <;> exact Ne.symm (noParent tid lt)
  · exact events
  · exact fun tid lt => frame.peers tid (noParent tid lt)
  · exact fun tid _ => frame.groups _

/-- Completing the parent release sleep changes one marker and leaves all
child projection, drain, wait and process witnesses valid on the extended trace. -/
theorem release_sleep_attempts {h s u es answers args idx}
    (old : AttemptRefinement installed (history h))
    (frame : PacketKernelFacts s u)
    (call : (Edge.mk s (.resume pid1 answers) u es).call = some ⟨pid1,230,args,some 0⟩)
    (empty : es = [])
    (attempts : (monAt installed (h ++ [⟨s,.resume pid1 answers,u,es⟩])).attempts =
      (monAt installed h).attempts.modify idx (fun x => {x with releaseSleep := true})) :
    AttemptRefinement installed (history (h ++ [⟨s,.resume pid1 answers,u,es⟩])) := by
  let e := Edge.mk s (.resume pid1 answers) u es
  have priorAt (j : Nat) (q : Attempt) (pos : (monAt installed (h ++ [e])).attempts[j]? = some q) :
      PriorAttempt (history h) q := by
    rw [attempts,Array.getElem?_modify] at pos
    cases prev : (monAt installed h).attempts[j]? with
    | none => simp [prev] at pos
    | some x =>
      by_cases same : idx = j
      · subst idx
        simp [prev] at pos
        subst q
        exact prior_attempt old prev x.emittedReply x.finishAt true rfl
      · simp [same,prev] at pos
        subst q
        exact prior_attempt old prev x.emittedReply x.finishAt x.releaseSleep rfl
  have nr (other : Nat) (neq : 230 ≠ other) : ∀ c, e.call = some c → c.tid = pid1 → c.nr ≠ other := by
    intro c seen _
    cases Option.some.inj (seen.symm.trans call)
    exact neq
  apply attempts_stream (e := e) rfl priorAt (nr _ (by decide)) (nr _ (by decide))
    (Successor.sinkRead_none_of_nr (nr _ (by decide)))
  · intro tid lt; rfl
  · intro tid lt
    have ne : pid1 ≠ tid := by rintro rfl; contradiction
    simp [e,childSelected,ne]
  · exact .inl empty
  · intro tid lt
    exact frame.peers tid (by rintro rfl; contradiction)
  · exact fun _ _ => frame.groups _

theorem packet_attempts_of_windows {h : List Edge} {e : Edge} {c id bs}
    (old : AttemptRefinement installed (history h)) (frame : PacketKernelFacts e.before e.after)
    (call : e.call = some c) (pid : c.tid = pid1) (write : c.nr = 1) (actor : e.actor = some pid1)
    (events : e.events = [.socketOutput id (.stream bs)])
    (windows : PacketAttemptWindows (history h) (history (h ++ [e]))) :
    AttemptRefinement installed (history (h ++ [e])) :=
  write_attempts_of_windows old frame call pid write actor (.inr ⟨id,bs,events⟩) windows

end ProvableZdr.Gate.Contracts.Wire
