/- A checked proof shape for the attempts half of C2. -/
import Lean
import ProvableZdr.Gate.Proof.Sub.EmitCuts.Arrival
import ProvableZdr.Gate.Proof.Sub.EmitCuts.InputClose
import ProvableZdr.Gate.Proof.Sub.EmitCuts.InputCloseFrame
import ProvableZdr.Gate.Proof.Successor

namespace ProvableZdr.Gate.Proof.Cleanup.C2
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Files

-- The successor module keeps the window and drain transport lemmas private.  This is the same
-- checked projection used by the packet-attempts transport, copied here so the input-close
-- transport remains in the `EmitCuts` module.
local macro "fromSuccessor% " n:ident : term => pure <| Lean.mkIdent
  (Lean.mkPrivateNameCore `ProvableZdr.Gate.Proof.Successor
    (`ProvableZdr.Gate.Proof.Successor ++ n.getId))

private structure PriorAttempt (tr : Trace) (q : Attempt) : Prop where
  reader : ∀ sink, q.pipes[1]? = some sink → ∃ r, OutputReader tr q sink r
  drain : ∀ run, childProjection tr q = some run → ∃ r, AttemptDrain tr q run r
  beforeWait : q.drained = true → ∀ run, childProjection tr q = some run →
    ∃ r, OutputReader tr q run.sink r ∧
      ∀ e, beforeChild tr q run.tid e → e.actor = some pid1 → BeforeWait e run.sink r
  processes : AttemptProcesses (attemptEdges tr q) q

private theorem prior_attempt {a : Trace} (src : AttemptRefinement installed a)
    {j : Nat} {old : Attempt} (prior : (monitor installed a).attempts[j]? = some old)
    (updated : Attempt) (same : updated = {old with inputClosed := true})
    (win : attemptEdges a updated = attemptEdges a old) :
    PriorAttempt a updated := by
  subst updated
  change attemptEdges a {old with inputClosed := true} = attemptEdges a old at win
  have proj : childProjection a {old with inputClosed := true} = childProjection a old := by
    unfold childProjection
    rw [win]
  have rd {sink r} (born : OutputReader a old sink r) :
      OutputReader a {old with inputClosed := true} sink r := by
    refine ⟨?_⟩
    rw [win]
    exact born.birth
  constructor
  · intro sink atSink
    obtain ⟨r,born⟩ := src.reader j old prior sink atSink
    exact ⟨r,rd born⟩
  · intro run pr
    obtain ⟨r,d⟩ := src.drain j old prior run (proj ▸ pr)
    exact ⟨r,rd d.origin,by simpa only [win] using d.resumedRead,
      by simpa only [drainReads,win] using d.readsAfterWait,
      by simpa only [drainReads,win] using d.chain,
      by simpa only [drainReads,win] using d.output,
      by simpa only [drainReads,win] using d.eof⟩
  · intro drained run pr
    obtain ⟨r,born,wait⟩ := src.beforeWaitDrained j old prior drained run (proj ▸ pr)
    exact ⟨r,rd born,by simpa only [beforeChild,win] using wait⟩
  · rw [win]
    have oldProcs := src.processes j old prior
    exact ⟨oldProcs.child,oldProcs.prepareFailed,oldProcs.forkFailed,oldProcs.kill⟩

private theorem attempts_stream {a b : Trace} {e : Edge}
    (edges : b.edges = a.edges ++ [e])
    (priorAt : ∀ (j : Nat) (q : Attempt), (monitor installed b).attempts[j]? = some q →
      PriorAttempt a q)
    (noFork : ∀ c, e.call = some c → c.tid = pid1 → c.nr ≠ 57)
    (noKill : ∀ c, e.call = some c → c.tid = pid1 → c.nr ≠ 62)
    (noRead : ∀ r sink, sinkRead? r sink e = none)
    (noExec : ∀ tid : Tid, 1 < tid.val → executed e tid = false)
    (parent : ∀ tid : Tid, 1 < tid.val → childSelected tid e = false)
    (events : e.events = [])
    (tasks : ∀ tid : Tid, 1 < tid.val →
      e.after.external.task? tid = e.before.external.task? tid)
    (procs : ∀ tid : Tid, 1 < tid.val →
      e.after.external.process? tid.toProcessId = e.before.external.process? tid.toProcessId) :
    AttemptRefinement installed b := by
  have win (q : Attempt) : attemptEdges b q = attemptEdges a q ∨
      attemptEdges b q = attemptEdges a q ++ [e] := by
    unfold attemptEdges
    rw [edges]
    exact (fromSuccessor% window_append) a.edges e (q.beginAt + 1) q.finishAt
  have child {j : Nat} {q : Attempt} {tid : Tid}
      (pos : (monitor installed b).attempts[j]? = some q) (t : q.child = some tid) :
      1 < tid.val := ((priorAt _ _ pos).processes.child tid t).1
  have cut (es : List Edge) (tid : Tid) (lo : 1 < tid.val) :=
    (fromSuccessor% deadline_quiet) es tid noKill events (tasks tid lo) (procs tid lo)
  constructor
  · intro j q pos sink atSink
    obtain ⟨r,origin⟩ := (priorAt _ _ pos).reader sink atSink
    rcases win q with stable | more
    · exact ⟨r,⟨by simpa only [stable] using origin.birth⟩⟩
    · exact ⟨r,(fromSuccessor% reader_more) more origin⟩
  · intro j q pos run pr
    rcases win q with stable | more
    · obtain ⟨r,d⟩ := (priorAt _ _ pos).drain run
        (by simpa only [childProjection,stable] using pr)
      exact ⟨r,⟨by simpa only [stable] using d.origin.birth⟩,
        by simpa only [stable] using d.resumedRead,
        by simpa only [drainReads,stable] using d.readsAfterWait,
        by simpa only [drainReads,stable] using d.chain,
        by simpa only [drainReads,stable] using d.output,
        by simpa only [drainReads,stable] using d.eof⟩
    · cases t : q.child with
      | none => simp [childProjection,t] at pr
      | some tid =>
        obtain ⟨proj,_,_⟩ := (fromSuccessor% window_child) more t
          (parent tid (child pos t)) (noExec tid (child pos t)) (cut _ tid (child pos t))
        obtain ⟨r,d⟩ := (priorAt _ _ pos).drain run (proj ▸ pr)
        exact ⟨r,(fromSuccessor% drain_more) d more (noRead _ _)⟩
  · intro j q pos drained run pr
    rcases win q with stable | more
    · obtain ⟨r,origin,turns⟩ := (priorAt _ _ pos).beforeWait drained run
        (by simpa only [childProjection,stable] using pr)
      exact ⟨r,⟨by simpa only [stable] using origin.birth⟩,
        by simpa only [beforeChild,stable] using turns⟩
    · cases t : q.child with
      | none => simp [childProjection,t] at pr
      | some tid =>
        obtain ⟨proj,runTid,past⟩ := (fromSuccessor% window_child) more t
          (parent tid (child pos t)) (noExec tid (child pos t)) (cut _ tid (child pos t))
        obtain ⟨r,origin,turns⟩ := (priorAt _ _ pos).beforeWait drained run (proj ▸ pr)
        refine ⟨r,(fromSuccessor% reader_more) more origin,?_⟩
        intro z member actor
        rw [runTid run pr] at member
        exact turns z ((runTid run pr).symm ▸ past z member) actor
  · intro j q pos
    have prior := (priorAt _ _ pos).processes
    rcases win q with stable | more
    · exact stable ▸ prior
    · rw [more]
      exact (fromSuccessor% processes_snoc) prior noFork

theorem attempts_step_of_inputClose_frame {h s w d u es}
    (inv : Invariant installed h s w) (source : MachineInv s) (target : MachineInv u)
    (site : gateSite h s d = .cleanup) (step : Engine.step P s d = .next u es)
    (emit : Emitting h s d) (closed : InputClose h ⟨s,d,u,es⟩)
    (frame : InputCloseFrame ⟨s,d,u,es⟩) :
    AttemptRefinement installed (history (h ++ [⟨s,d,u,es⟩])) := by
  let e : Edge := ⟨s,d,u,es⟩
  obtain ⟨i,q,_,_,_,monEq⟩ := closed.monitor
  obtain ⟨_,_,_,_,_,seen,_,_,_,_,_,_,_⟩ := closed
  have priorAt (j : Nat) (q : Attempt)
      (pos : (monitor installed (history (h ++ [e]))).attempts[j]? = some q) :
      PriorAttempt (history h) q := by
    change (monAt installed (h ++ [e])).attempts[j]? = some q at pos
    rw [monEq] at pos
    rw [Array.getElem?_modify] at pos
    cases old : (monAt installed h).attempts[j]? with
    | none => simp [old] at pos
    | some x =>
      by_cases sameIndex : j = i
      · subst j
        have eqOpt : some {x with inputClosed := true} = some q := by
          simpa [old] using pos
        have qeq : q = {x with inputClosed := true} := (Option.some.inj eqOpt).symm
        subst q
        apply prior_attempt inv.endpoint.refined.attempts old
          {x with inputClosed := true} rfl
        simp [attemptEdges]
      ·
        have eqOpt : some x = some q := by
          simpa [sameIndex,Ne.symm sameIndex,old] using pos
        have qeq : q = x := (Option.some.inj eqOpt).symm
        subst q
        constructor
        · intro sink atSink
          obtain ⟨r,born⟩ := inv.endpoint.refined.attempts.reader _ _ old sink atSink
          exact ⟨r,born⟩
        · intro run pr
          exact inv.endpoint.refined.attempts.drain _ _ old run pr
        · intro drained run pr
          exact inv.endpoint.refined.attempts.beforeWaitDrained _ _ old drained run pr
        · exact inv.endpoint.refined.attempts.processes _ _ old
  have nr (other : Nat) (neq : 3 ≠ other) :
      ∀ c, e.call = some c → c.tid = pid1 → c.nr ≠ other := by
    intro c call _
    obtain rfl := Option.some.inj (call.symm.trans seen)
    exact neq
  have actor : e.actor = some pid1 := by
    exact (Files.actor_of_call seen).trans rfl
  have noParent (tid : Tid) (lt : 1 < tid.val) : tid ≠ pid1 := by
    intro eq
    subst tid
    exact (by decide : ¬ 1 < pid1.val) lt
  apply attempts_stream (e := e) rfl priorAt (nr _ (by decide)) (nr _ (by decide))
    (Successor.sinkRead_none_of_nr (nr _ (by decide)))
  · intro tid lt
    have neq := noParent tid lt
    cases dec : e.decision <;> simp [executed,dec]
    have cur : e.before.external.current = some pid1 := by
      simpa [Edge.actor,dec] using actor
    simp [cur,Ne.symm neq]
  · intro tid lt
    cases dec : e.decision <;> simp [childSelected,dec]
    all_goals simp_all [Edge.actor,dec] <;> exact Ne.symm (noParent tid lt)
  · exact frame.1
  · intro tid lt
    exact frame.2.1 tid lt
  · intro tid lt
    exact frame.2.2 tid lt

/-- Transport attempts when the emitting edge has the quiet parent-syscall frame.
The hypotheses are the exact obligations consumed by `Successor.attempts_quiet_syscall`.
This is the proof route for `attempts_step` once the frame is supplied. -/
theorem attempts_step_of_quiet_syscall {h s w d u es}
    (inv : Invariant installed h s w)
    (attempts : (monAt installed (h ++ [⟨s,d,u,es⟩])).attempts =
      (monAt installed h).attempts)
    (noFork : ∀ c, (Edge.mk s d u es).call = some c → c.tid = pid1 → c.nr ≠ 57)
    (noKill : ∀ c, (Edge.mk s d u es).call = some c → c.tid = pid1 → c.nr ≠ 62)
    (noRead : ∀ r sink, sinkRead? r sink ⟨s,d,u,es⟩ = none)
    (noExec : ∀ tid : Tid, 1 < tid.val → executed ⟨s,d,u,es⟩ tid = false)
    (parent : ∀ tid : Tid, 1 < tid.val → childSelected tid ⟨s,d,u,es⟩ = false)
    (events : es = [])
    (tasks : ∀ tid : Tid, 1 < tid.val → u.external.task? tid = s.external.task? tid)
    (procs : ∀ tid : Tid, 1 < tid.val →
      u.external.process? tid.toProcessId = s.external.process? tid.toProcessId) :
    AttemptRefinement installed (history (h ++ [⟨s,d,u,es⟩])) := by
  exact Successor.attempts_quiet_syscall (e := ⟨s,d,u,es⟩)
    inv.endpoint.refined.attempts rfl attempts noFork noKill noRead noExec parent events tasks procs

end ProvableZdr.Gate.Proof.Cleanup.C2
