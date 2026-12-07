import ProvableZdr.Gate.Proof.Sub.PhaseWindows.ChildArrival
import ProvableZdr.Gate.Proof.Sub.ChildExec.Unreaped
import ProvableZdr.Gate.Proof.Sub.ParkedPid1.Needs
import ProvableZdr.Gate.Proof.Sub.ParkedPid1.Transport
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Archive
import ProvableZdr.Gate.Contracts.Attempt.Child

/-! # `ChildEmitAttempts` from the fresh-projection drain

An emitting edge of a task other than PID 1 outside `/engine` keeps the monitor (`child_mon`), so
the attempt rows are the same before and after it. Row by row:
* a finished attempt keeps its window (its finish precedes the edge), hence its projection and
  drain facts (`projection_closed`, `attemptDrain_of_edges`);
* the active attempt is the child's, and its window grows by the edge (`window_snoc`). The edge
  is no PID-1 read. The child is not reaped yet: a PID-1 `wait4` returning it in the window would
  remove its group from the outstanding-child record, and no further completed fork is possible in the attempt
  (`unreapedExact`). So an old projection has no drain read (every
  read follows such a `wait4`), and its drain facts carry to any new projection (`carry_unread`);
  `drained` is false.
* the active attempt without an old projection: the old window has no cut and no exec. The edge
  is not an exec (`ChildEmitNoExec`), so a new projection comes from a new deadline cut, the
  first mode of `FreshProjectionDrain`. -/

namespace ProvableZdr.Gate.Proof.Sub.ChildAssembly
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs.EngineProjection
open Sub.ExecIsolation Sub.PhaseWindows

/-- Premise (exec replies emit nothing): an emitting edge of a task other than PID 1 outside
`/engine` is not its exec. A successful `execve` reply writes no pipe and reports no exit, so with
`ChildFrame` and `child_mon` it is a `NoEmission` edge. -/
def ChildEmitNoExec : Prop :=
  ∀ {h : List Edge} {s u : KernelState} {w : Cursor} {d : Decision} {es : List Event} {tid : Tid},
    Invariant installed h s w → MachineInv s → engineTurn s d = false → actor s d = some tid →
    tid ≠ pid1 → Engine.step P s d = .next u es → ChildFrame ⟨s, d, u, es⟩ → Emitting h s d →
    executed ⟨s, d, u, es⟩ tid = false

namespace EmitAttemptsProof

/-- A projection names the attempt's child and both pipes. -/
theorem proj_fields {tr : Trace} {q : Attempt} {run : ChildRun}
    (projected : childProjection tr q = some run) :
    q.child = some run.tid ∧ q.pipes[0]? = some run.source ∧ q.pipes[1]? = some run.sink := by
  unfold childProjection at projected
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at projected
  obtain ⟨tid, child, source, p0, sink, p1, projected⟩ := projected
  split at projected
  · simp only [Option.bind_eq_some_iff, Option.some.injEq] at projected
    obtain ⟨_, _, rfl⟩ := projected
    exact ⟨child, p0, p1⟩
  · cases projected
    exact ⟨child, p0, p1⟩

/-- A projection without a deadline cut retains an exec of the child. -/
theorem exec_of_uncut {tr : Trace} {q : Attempt} {run : ChildRun} {tid : Tid}
    (projected : childProjection tr q = some run) (child : q.child = some tid)
    (uncut : deadlinePrefix tid (attemptEdges tr q) = none) :
    ∃ x ∈ attemptEdges tr q, executed x tid = true := by
  unfold childProjection at projected
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at projected
  obtain ⟨tid', child', _, _, _, _, projected⟩ := projected
  obtain rfl : tid' = tid := Option.some.inj (child'.symm.trans child)
  simp only [uncut, Option.getD_none, Option.isSome_none] at projected
  split at projected
  · simp [guard] at projected
    cases projected
  next exec tail eq =>
    have head := List.head?_dropWhile_not (fun e => !executed e tid') (attemptEdges tr q)
    rw [eq] at head
    exact ⟨exec, (List.dropWhile_sublist _).subset (by rw [eq]; exact List.mem_cons_self ..),
      by simpa using head⟩

/-- An edge without a PID-1 call reads no attempt sink. -/
theorem noRead_of {e : Edge} (notPid1 : ∀ c, e.call = some c → c.tid ≠ pid1)
    (reader : OpenFileId) (sink : PipeId) : sinkRead? reader sink e = none := by
  unfold sinkRead?
  cases call : e.call with
  | none => rfl
  | some c =>
    simp [notPid1 c call]
    intro _ g
    cases g

/-- Appending an edge that reads no sink keeps the drain reads. -/
theorem drainReads_snoc {a b : Trace} {q : Attempt} {reader : OpenFileId} {sink : PipeId}
    {edge : Edge} (edges : attemptEdges b q = attemptEdges a q ++ [edge])
    (noRead : sinkRead? reader sink edge = none) :
    drainReads b q reader sink = drainReads a q reader sink := by
  simp [drainReads, edges, List.zipIdx_append, List.filterMap_append, noRead]

/-- Drain facts without reads carry over an appended edge that reads no sink, to any run on the
same sink. -/
theorem carry_unread {a b : Trace} {q : Attempt} {run run' : ChildRun} {reader : OpenFileId}
    {edge : Edge} (old : AttemptDrain a q run reader)
    (edges : attemptEdges b q = attemptEdges a q ++ [edge])
    (noRead : sinkRead? reader run.sink edge = none) (sink : run'.sink = run.sink)
    (empty : drainReads a q reader run.sink = []) : AttemptDrain b q run' reader := by
  have new := ParkedPid1.attemptDrain_snoc old edges noRead
  have reads : drainReads b q reader run'.sink = [] := by
    rw [sink, drainReads_snoc edges noRead, empty]
  refine ⟨sink ▸ new.origin, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sink]; exact new.resumedRead
  · intro j chunk member
    rw [reads] at member
    cases member
  · rw [reads]; exact .nil _
  · rw [sink]; exact new.output
  · rw [sink]; exact new.eof

end EmitAttemptsProof

open EmitAttemptsProof in
/-- An emitting child edge preserves the recorded drain. A measured PID-1 wait excludes an
old drain read while this child is alive, and only a fresh projection needs a new drain. -/
private theorem childEmitAttempts_of_unreaped
    (live : ∀ {h s w tid task i q} {k : Nat} {x : Edge} {c : Call}, Invariant installed h s w →
      MachineInv s → tid ≠ pid1 → s.external.task? tid = some task → (monAt installed h).active = some i →
      (monAt installed h).attempts[i]? = some q → q.child = some tid →
      (attemptEdges (history h) q)[k]? = some x → x.call = some c → c.tid = pid1 → c.nr = 61 →
      c.args.arg1 = BitVec.ofNat 64 tid.val → c.result = some (Int.ofNat tid.val) → False)
    (marker : GateChildMarker) (noExec : ChildEmitNoExec)
    (fresh : ParkedPid1.FreshProjectionDrain) : ChildEmitAttempts := by
  intro h s u w d es tid inv mi gate act other step frame emit facts
  have mon := child_mon marker inv mi frame facts act other gate step
  have same : (monitor installed (history (h ++ [⟨s, d, u, es⟩]))).attempts =
      (monitor installed (history h)).attempts := by
    change (monAt installed (h ++ [⟨s, d, u, es⟩])).attempts = _
    rw [mon]
  have notPid1 : ∀ c, (Edge.mk s d u es).call = some c → c.tid ≠ pid1 := by
    intro c call
    have a := call_actor call
    rw [act] at a
    cases Option.some.inj a
    exact other
  obtain ⟨task, found⟩ := actor_task mi act step
  obtain ⟨a, qa, active, rowA, childA⟩ := active_child inv other found
  have quiet : ∀ k < (history h).edges.length,
      Launch.Send82Quiet (monAt installed ((history h).edges.take k)) :=
    fun k hk => Launch.send82Quiet_of_invariant inv k (Nat.le_of_lt hk)
  have windows := Launch.strictWindowInv_monAt installed h quiet
  have old := inv.endpoint.refined.attempts
  have rows : ∀ (i : Nat) q, (monitor installed (history h)).attempts[i]? = some q → ∀ run,
      childProjection (history (h ++ [⟨s, d, u, es⟩])) q = some run →
      (∃ reader, AttemptDrain (history (h ++ [⟨s, d, u, es⟩])) q run reader) ∧
      (q.drained = true → ∃ reader,
        OutputReader (history (h ++ [⟨s, d, u, es⟩])) q run.sink reader ∧
        ∀ x, beforeChild (history (h ++ [⟨s, d, u, es⟩])) q run.tid x → x.actor = some pid1 →
          BeforeWait x run.sink reader) := by
    intro i q row run proj
    by_cases isActive : i = a
    · subst isActive
      obtain rfl : q = qa := Option.some.inj (row.symm.trans rowA)
      have open_ : q.finishAt = none := (windows.win.open_iff _ _ row).mpr active
      have begun : q.beginAt < h.length := (windows.lt _ _ row).1
      have window : attemptEdges (history (h ++ [⟨s, d, u, es⟩])) q =
          attemptEdges (history h) q ++ [⟨s, d, u, es⟩] :=
        Extra.EngineReplay.window_snoc open_ open_ rfl begun
      obtain ⟨childR, p0, p1⟩ := proj_fields proj
      cases prior : childProjection (history h) q with
      | some run0 =>
        obtain ⟨reader, drain0⟩ := old.drain i q row run0 prior
        obtain ⟨child0, _, sink0⟩ := proj_fields prior
        have tid0 : run0.tid = tid := Option.some.inj (child0.symm.trans childA)
        have sinkEq : run.sink = run0.sink := Option.some.inj (p1.symm.trans sink0)
        have empty : drainReads (history h) q reader run0.sink = [] := by
          cases reads : drainReads (history h) q reader run0.sink with
          | nil => rfl
          | cons r rest =>
            exfalso
            obtain ⟨k, _, x, c, pos, call, who, nr, arg, res⟩ :=
              drain0.readsAfterWait r.1 r.2 (by rw [reads]; exact List.mem_cons_self ..)
            rw [tid0] at arg res
            exact live inv mi other found active row childA pos call who nr arg res
        refine ⟨⟨reader, carry_unread drain0 window (noRead_of notPid1 _ _) sinkEq empty⟩, ?_⟩
        intro drained
        obtain ⟨j, last⟩ := drain0.eof drained
        rw [empty] at last
        cases last
      | none =>
        have uncutOld : deadlinePrefix tid (attemptEdges (history h) q) = none := by
          cases cut : deadlinePrefix tid (attemptEdges (history h) q) with
          | none => rfl
          | some _ =>
            obtain ⟨_, again, _⟩ := Contracts.Attempt.childProjection_some childA p0 p1
              (.inl (by rw [cut]; rfl))
            rw [prior] at again
            cases again
        cases cut : deadlinePrefix tid (attemptEdges (history (h ++ [⟨s, d, u, es⟩])) q) with
        | some part =>
          obtain ⟨reader, drain, waits⟩ := fresh inv mi gate act other step frame emit row prior proj
            (.inl ⟨part, uncutOld, cut⟩)
          exact ⟨⟨reader, drain⟩, fun drained => ⟨reader, waits drained⟩⟩
        | none =>
          exfalso
          have childT : q.child = some tid := childA
          obtain ⟨x, member, ran⟩ := exec_of_uncut proj childT cut
          rw [window] at member
          rcases List.mem_append.mp member with early | last
          · obtain ⟨_, again, _⟩ := Contracts.Attempt.childProjection_some childA p0 p1
              (.inr ⟨x, early, ran⟩)
            rw [prior] at again
            cases again
          · obtain rfl := List.mem_singleton.mp last
            rw [noExec inv mi gate act other step frame emit] at ran
            cases ran
    · have closed : q.finishAt ≠ none := fun none_ =>
        isActive (Option.some.inj (((windows.win.open_iff _ _ row).mp none_).symm.trans active))
      obtain ⟨f, fin⟩ := Option.ne_none_iff_exists'.mp closed
      have lt : f < h.length := (windows.lt _ _ row).2 f fin
      have edges : attemptEdges (history (h ++ [⟨s, d, u, es⟩])) q = attemptEdges (history h) q := by
        simp only [attemptEdges, fin, Option.getD_some, List.take_append_of_le_length lt]
      have prior : childProjection (history h) q = some run :=
        (Extra.EngineReplay.projection_closed fin lt).symm.trans proj
      refine ⟨?_, fun drained => ?_⟩
      · obtain ⟨reader, drain0⟩ := old.drain i q row run prior
        exact ⟨reader, ParkedPid1.attemptDrain_of_edges edges drain0⟩
      · obtain ⟨reader, origin, waits⟩ := old.beforeWaitDrained i q row drained run prior
        refine ⟨reader, ParkedPid1.outputReader_of_edges edges origin, fun x before pid => ?_⟩
        have same : beforeChild (history (h ++ [⟨s, d, u, es⟩])) q run.tid x ↔
            beforeChild (history h) q run.tid x := by
          unfold beforeChild
          rw [edges]
        exact waits x (same.mp before) pid
  refine ⟨fun i q pos run proj => ?_, fun i q pos drained run proj => ?_⟩
  · rw [same] at pos
    exact (rows i q pos run proj).1
  · rw [same] at pos
    exact (rows i q pos run proj).2 drained

/-- This form uses the measured zero wait flags and the active child's outstanding PID. -/
theorem childEmitAttempts_of_exact (marker : GateChildMarker) (noExec : ChildEmitNoExec)
    (fresh : ParkedPid1.FreshProjectionDrain) : ChildEmitAttempts :=
  fun inv => childEmitAttempts_of_unreaped (fun src _ off => Sub.ChildExec.unreapedExact src off)
    marker noExec fresh inv

end ProvableZdr.Gate.Proof.Sub.ChildAssembly
