import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Archive
import ProvableZdr.Gate.Proof.Engine
import ProvableZdr.Gate.Proof.CallActor
import ProvableZdr.Gate.Proof.Launch.AttemptMonitorHistory
import ProvableZdr.Gate.Proof.Machine.ExtraDefs
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Calls

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserPrelude

/-- Every live engine state identifies its active attempt and both pipe identities. -/
theorem activeAttempt {h s tid task} (held : EngineReplay h s)
    (child : tid ≠ pid1) (found : s.external.task? tid = some task) (live : task.exitWork = none)
    (image : childExecutable s tid = some 4) :
    ∃ i q run joint, Recorded h i q run joint ∧ (monAt installed h).active = some i ∧
      run.tid = tid ∧ q.child = some tid := by
  obtain ⟨i,q,run,joint,_,_,_,_,rfl,rec,active,_,_,_,_⟩ := held.locate tid task child found live image
  exact ⟨i,q,run,joint,rec,active,rfl,rec.channels.1⟩

/-- The source process domain and monitor identify the actor even during staged exit,
where a live replay locator is no longer required. -/
theorem activeOfTurn {h w s d} (inv : Invariant installed h s w) (turn : engineTurn s d = true) :
    ∃ tid i q, actor s d = some tid ∧ tid ≠ pid1 ∧
      (monAt installed h).active = some i ∧ (monAt installed h).attempts[i]? = some q ∧
      q.child = some tid := by
  cases who : actor s d with
  | none => simp [engineTurn,who] at turn
  | some tid =>
    have atEngine : tid ≠ pid1 ∧ childExecutable s tid = some 4 := by
      simpa [engineTurn,who,childExecutable] using turn
    cases found : s.external.task? tid with
    | none => simp [childExecutable,found] at atEngine
    | some task =>
      have out := (inv.endpoint.refined.lifetime.domain.task tid
        (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some found))).resolve_left atEngine.1
      rw [Launch.outstandingChild_eq_active installed h inv.endpoint.monitor] at out
      have active := out.symm
      simp only [Launch.activeChild,Option.bind_eq_some_iff] at active
      obtain ⟨q,⟨i,a,row⟩,child⟩ := active
      split at child <;> try contradiction
      exact ⟨tid,i,q,rfl,atEngine.1,a,row,child⟩

/-- A child turn cannot create the parent's clock-overflow record. The old prefix cannot
already have one while the current attempt has a child. -/
theorem overflow {h s w d u es i q tid} (inv : Invariant installed h s w)
    (turn : engineTurn s d = true) (active : (monAt installed h).active = some i)
    (row : (monAt installed h).attempts[i]? = some q) (child : q.child = some tid) :
    OverflowCleanup installed (h ++ [⟨s,d,u,es⟩]) u := by
  rintro ⟨e,member,bad⟩
  rcases List.mem_append.mp member with old | last
  · obtain ⟨_,⟨j,t,_,which,hit,_,_,absent,_⟩,_⟩ := inv.endpoint.overflow ⟨e,old,bad⟩
    cases Option.some.inj (active.symm.trans which)
    cases Option.some.inj (row.symm.trans hit)
    rw [absent] at child
    contradiction
  · obtain rfl := List.mem_singleton.mp last
    obtain ⟨c,_,call,parent,_⟩ := bad
    simp [engineTurn,call_actor call,parent] at turn

/-- The child never changes monitor positions or attempt fields directly. A write must name
the recorded stdout pipe for this monitor step to preserve validity. -/
theorem monitorStepOfCall {h w s d u es c i q}
    (_inv : Invariant installed h s w) (frame : ChildFrame ⟨s,d,u,es⟩)
    (facts : EdgeFacts installed ⟨s,d,u,es⟩) (turn : engineTurn s d = true)
    (seen : (Edge.mk s d u es).call = some c) (active : (monAt installed h).active = some i)
    (row : (monAt installed h).attempts[i]? = some q) (child : q.child = some c.tid)
    (write : c.nr = 1 ∨ c.nr = 20 → ∃ f p, (Edge.mk s d u es).callFile c = some f ∧
      f.target = .pipe p ∧ q.pipes[1]? = some p) :
    monAt installed (h ++ [⟨s,d,u,es⟩]) = {monAt installed h with pos := (monAt installed h).pos + 1} := by
  have who := call_actor seen
  have known : c.tid ≠ pid1 ∧ childExecutable s c.tid = some 4 := by
    simpa [engineTurn,who,childExecutable] using turn
  have allowed := (facts.permitted c seen).1
  change (if c.tid = pid1 then _ else if childExecutable s c.tid = some 4 then _ else _) at allowed
  rw [ite_eq_right known.1,ite_eq_left known.2] at allowed
  have noKill : c.nr ≠ 62 := fun eq => (by decide : 62 ∉ Llama2c.allowedNumbers) (eq ▸ allowed)
  let e := Edge.mk s d u es
  have silent := frame.isolated
  have out : e.events.filterMap installed.vsock.output = [] := silent.1
  have ns : installed.nsm.observe e = ([],[]) := nsm_silent silent.2
  have projected : observe installed (monAt installed h) e = monAt installed h := by
    change e.call = some c at seen
    by_cases writes : c.nr = 1 ∨ c.nr = 20
    · obtain ⟨f,p,file,target,pipe⟩ := write writes
      change e.callFile c = some f at file
      rcases writes with nr | nr <;>
        simp [observe,out,ns,seen,known.1,active,row,child,nr,file,target,pipe,
          e,show ((s.external.task? c.tid).bind (fun t => s.external.space? t.space)).bind (·.executable) = some 4 from known.2,
          Id.run,bind,pure,forIn] <;> rw [←active]
    · simp only [not_or] at writes
      simp [observe,out,ns,seen,known.1,noKill,active,row,child,writes.1,writes.2,
        Id.run,bind,pure,forIn]
  have fold : monAt installed (h ++ [e]) =
      {observe installed (monAt installed h) e with pos := (monAt installed h).pos + 1} := by
    simp only [monAt,monitor,List.foldl_append,List.foldl_cons,List.foldl_nil]
  exact fold.trans (congrArg (fun m : Monitor => {m with pos := (monAt installed h).pos + 1}) projected)

/-- The child never changes monitor positions or attempt fields directly. A write must name
the recorded stdout pipe for this monitor step to preserve validity. -/
theorem monitor_of_call {h w s d u es c i q}
    (inv : Invariant installed h s w) (frame : ChildFrame ⟨s,d,u,es⟩)
    (facts : EdgeFacts installed ⟨s,d,u,es⟩) (turn : engineTurn s d = true)
    (seen : (Edge.mk s d u es).call = some c) (active : (monAt installed h).active = some i)
    (row : (monAt installed h).attempts[i]? = some q) (child : q.child = some c.tid)
    (write : c.nr = 1 ∨ c.nr = 20 → ∃ f p, (Edge.mk s d u es).callFile c = some f ∧
      f.target = .pipe p ∧ q.pipes[1]? = some p) :
    (monAt installed (h ++ [⟨s,d,u,es⟩])).valid = true := by
  rw [monitorStepOfCall inv frame facts turn seen active row child write]
  exact inv.endpoint.monitor

/-- A call-free engine turn contributes neither a monitor action nor a device observation. -/
theorem monitorStepNoCall {h w s d u es} (_inv : Invariant installed h s w)
    (frame : ChildFrame ⟨s,d,u,es⟩) (none : (Edge.mk s d u es).call = Option.none) :
    monAt installed (h ++ [⟨s,d,u,es⟩]) = {monAt installed h with pos := (monAt installed h).pos + 1} := by
  let e := Edge.mk s d u es
  have out : e.events.filterMap installed.vsock.output = [] := frame.isolated.1
  have ns : installed.nsm.observe e = ([],[]) := nsm_silent frame.isolated.2
  change e.call = Option.none at none
  have projected : observe installed (monAt installed h) e = monAt installed h := by
    simp [observe,none,out,ns,Id.run,bind,pure,forIn]
  have fold : monAt installed (h ++ [e]) =
      {observe installed (monAt installed h) e with pos := (monAt installed h).pos + 1} := by
    simp only [monAt,monitor,List.foldl_append,List.foldl_cons,List.foldl_nil]
  exact fold.trans (congrArg (fun m : Monitor => {m with pos := (monAt installed h).pos + 1}) projected)

/-- A call-free engine turn contributes neither a monitor action nor a device observation. -/
theorem monitor_no_call {h w s d u es} (inv : Invariant installed h s w)
    (frame : ChildFrame ⟨s,d,u,es⟩) (none : (Edge.mk s d u es).call = Option.none) :
    (monAt installed (h ++ [⟨s,d,u,es⟩])).valid = true := by
  rw [monitorStepNoCall inv frame none]
  exact inv.endpoint.monitor

/-- All source engine turns, including exit work, exclude an observed clock overflow. -/
theorem overflowOfTurn {h s w d u es} (inv : Invariant installed h s w) (turn : engineTurn s d = true) :
    OverflowCleanup installed (h ++ [⟨s,d,u,es⟩]) u := by
  obtain ⟨_,_,_,_,_,a,row,child⟩ := activeOfTurn inv turn
  exact overflow inv turn a row child

/-- A pending engine write names an occupied standard descriptor. Only the identity of
its pipe relative to the original attempt is needed from the descriptor lifetime. -/
theorem writeChannel {s u : KernelState} {ans es c} {q : Attempt}
    (mi : MachineInv s) (occupied : EngineOccupied s) (who : EngineAt s c.tid)
    (seen : (Edge.mk s (.reply ans) u es).call = some c) (write : c.nr = 1 ∨ c.nr = 20)
    (identity : ∀ n ∈ [1,2], ∀ f p, descriptorFile? s c.tid n = some f → f.target = .pipe p →
      q.pipes[1]? = some p) :
    ∃ f p, (Edge.mk s (.reply ans) u es).callFile c = some f ∧ f.target = .pipe p ∧ q.pipes[1]? = some p := by
  obtain ⟨call,_,nr,args,_⟩ := Contracts.Attempt.call_reply rfl seen
  obtain ⟨entry,_⟩ := mi.childCalls.engine.pending c.tid who.1 call who.2
  have fd : c.args.arg1 = 1 ∨ c.args.arg1 = 2 := by
    have ok := entry.args
    rw [←nr,←args] at ok
    have allowed : Llama2c.fdIn c.args.arg1 [1,2] = true := by
      rcases write with op | op <;> rw [op] at ok
      · exact ok
      · exact (Bool.and_eq_true_iff.mp ok).1
    simpa [Llama2c.fdIn] using allowed
  let n := (c.args.arg1.setWidth 32).toNat
  have small : n ∈ [1,2] := by rcases fd with a | a <;> simp [n,a]
  obtain ⟨found,phase,_⟩ := Contracts.Attempt.ref_task call
  obtain ⟨f,file⟩ := occupied _ _ who.1 found (fun _ atExit => by rw [phase] at atExit; contradiction)
    who.2 n (List.mem_cons_of_mem _ small)
  have isEngine := mi.childFds.engine c.tid n f who.1 who.2 file
  obtain ⟨p,target⟩ : ∃ p, f.target = .pipe p := by
    rcases isEngine with stdio | ⟨large,_⟩
    · exact stdio.pipe
    · have low : n < 3 := by rcases fd with a | a <;> simp [n,a]
      exact (Nat.not_le_of_gt low large).elim
  exact ⟨f,p,file,target,identity n small f p file target⟩


end ProvableZdr.Gate.Proof.Extra.EngineReplay
