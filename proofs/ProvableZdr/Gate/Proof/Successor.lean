import ProvableZdr.Gate.Proof.Engine
import ProvableZdr.Gate.Contracts.Wire.WrapperCut
import ProvableZdr.Gate.Contracts.Cleanup.ScrubFetch
import LinuxUserProofs.VM.Agrees
import LinuxUserProofs.Step.Effect
import LinuxUserProofs.Step.Tasks

namespace ProvableZdr.Gate.Proof.Successor
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

private theorem window_append {α : Type} (xs : List α) (e : α) (start : Nat) (stop : Option Nat) :
    let window (ys : List α) := (ys.take (stop.getD ys.length + 1)).drop start
    window (xs ++ [e]) = window xs ∨ window (xs ++ [e]) = window xs ++ [e] := by
  have drop {ys : List α} : (ys ++ [e]).drop start = ys.drop start ∨
      (ys ++ [e]).drop start = ys.drop start ++ [e] := by
    rw [List.drop_append]
    cases start - ys.length with
    | zero => simp
    | succ n => simp
  cases stop with
  | none => simpa [List.take_of_length_le] using drop (ys := xs)
  | some n =>
    by_cases done : n + 1 ≤ xs.length
    · left; simp [List.take_append_of_le_length done]
    · have over := Nat.le_of_not_ge done
      have ext : (xs ++ [e]).length ≤ n+1 := by simp; omega
      simpa [List.take_of_length_le over, List.take_of_length_le ext] using drop (ys := xs)

@[reducible] private def cutBefore {α : Type} (start permitted stop live : α → Bool) (xs : List α) :
    Option (List α) := do
  let before := xs.takeWhile start
  let rest := xs.drop before.length
  let z ← rest.head?
  guard (permitted z)
  let segment := rest.takeWhile stop
  let _ ← rest[segment.length]?
  guard (segment.all live)
  return before ++ segment

private theorem cut_append {α : Type} (start permitted stop live : α → Bool)
    (xs : List α) (e : α) (noStart : start e = true) (noStop : stop e = true) :
    cutBefore start permitted stop live (xs ++ [e]) = cutBefore start permitted stop live xs := by
  unfold cutBefore
  rw [List.takeWhile_append]
  by_cases all : (xs.takeWhile start).length = xs.length
  · simp [all,noStart]
  · simp only [all,ite_false]
    let rest := xs.drop (xs.takeWhile start).length
    have inside : (xs.takeWhile start).length < xs.length :=
      Nat.lt_of_le_of_ne (List.takeWhile_sublist _).length_le all
    have after : (xs ++ [e]).drop (xs.takeWhile start).length = rest ++ [e] := by
      simp [rest,List.drop_append,Nat.sub_eq_zero_of_le (Nat.le_of_lt inside)]
    rw [after]
    change (do let z ← (rest ++ [e]).head?; guard (permitted z)
               let segment := (rest ++ [e]).takeWhile stop
               let _ ← (rest ++ [e])[segment.length]?
               guard (segment.all live); pure (xs.takeWhile start ++ segment)) =
           (do let z ← rest.head?; guard (permitted z)
               let segment := rest.takeWhile stop
               let _ ← rest[segment.length]?
               guard (segment.all live); pure (xs.takeWhile start ++ segment))
    have ne : rest ≠ [] := by
      intro nil
      have len := congrArg List.length nil
      simp [rest] at len
      omega
    have head : (rest ++ [e]).head? = rest.head? := by
      cases h : rest with
      | nil => exact (ne h).elim
      | cons x tail => rfl
    rw [head]
    congr 1
    funext z
    congr 1
    funext _
    rw [List.takeWhile_append]
    by_cases final : (rest.takeWhile stop).length = rest.length
    · simp [final,noStop]
    · have j : (rest.takeWhile stop).length < rest.length :=
        Nat.lt_of_le_of_ne (List.takeWhile_sublist _).length_le final
      simp only [final,ite_false,List.getElem?_append_left j]

private theorem deadline_quiet {e : Edge} (es : List Edge) (tid : Tid)
    (noKill : ∀ c, e.call = some c → c.tid = pid1 → c.nr ≠ 62) (events : e.events = [])
    (tasks : e.after.external.task? tid = e.before.external.task? tid)
    (procs : e.after.external.process? tid.toProcessId = e.before.external.process? tid.toProcessId) :
    deadlinePrefix tid (es ++ [e]) = deadlinePrefix tid es := by
  unfold deadlinePrefix
  apply cut_append (xs := es) (e := e)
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
        rw [events]
        cases task.exitWork <;> cases proc.groupExit <;> cases proc.exitStatus <;> simp

/-- Removing all pre-exec edges leaves the original child suffix, with at most
one new parent edge. An empty suffix stays empty if this edge cannot exec. -/
private theorem drop_nonexec {α} (p : α → Bool) (es : List α) (e : α) (skip : p e = true) :
    (es ++ [e]).dropWhile p = es.dropWhile p ∨
      ∃ x xs, es.dropWhile p = x :: xs ∧ (es ++ [e]).dropWhile p = x :: (xs ++ [e]) := by
  rw [List.dropWhile_append]
  cases h : es.dropWhile p with
  | nil => simp [skip]
  | cons x xs => exact .inr ⟨x,xs,rfl,rfl⟩

private def between {α : Type} (selected : α → Bool) (es : List α) (e : α) : Prop :=
  ∃ pre tail next post, es = pre ++ e :: (tail ++ next :: post) ∧
    selected e = false ∧ selected next = true

private theorem between_last {α : Type} {sel : α → Bool} {es : List α} {e z}
    (parent : sel z = false) (src : between sel (es ++ [z]) e) : between sel es e := by
  obtain ⟨pre,mid,next,post,split,own,later⟩ := src
  rcases List.eq_nil_or_concat post with rfl | ⟨rest,last,rfl⟩
  · have decomp : es ++ [z] = (pre ++ e :: mid) ++ [next] := by simpa using split
    cases (List.append_singleton_inj.mp decomp).2
    simp_all
  · have decomp : es ++ [z] = (pre ++ e :: (mid ++ next :: rest)) ++ [last] := by
      simpa [List.concat_eq_append] using split
    exact ⟨pre,mid,next,rest,(List.append_singleton_inj.mp decomp).1,own,later⟩

private theorem extended_pos {α : Type} {es : List α} {e x} {n : Nat}
    (pos : es[n]? = some x) : (es ++ [e])[n]? = some x := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp pos).choose]
  exact pos

private theorem chain_snoc {es : List Edge} {sink init reads} (chain : ReadChain es sink init reads)
    (e : Edge) : ReadChain (es ++ [e]) sink init reads := by
  induction chain with
  | nil => exact .nil _
  | read pos before after con eof _ ih => exact .read (extended_pos pos) before after con eof ih

private theorem processes_snoc {es : List Edge} {q e} (prior : AttemptProcesses es q)
    (noFork : ∀ c, e.call = some c → c.tid = pid1 → c.nr ≠ 57) :
    AttemptProcesses (es ++ [e]) q := by
  constructor
  · intro tid f
    obtain ⟨lo,hi,z,mem,c,call,np,nr,value⟩ := prior.child tid f
    exact ⟨lo,hi,z,List.mem_append_left _ mem,c,call,np,nr,value⟩
  · intro fail
    obtain ⟨zero,old⟩ := prior.prepareFailed fail
    refine ⟨zero,?_⟩
    intro z mem c call
    rcases List.mem_append.mp mem with keep | last
    · exact old z keep c call
    · obtain rfl := List.mem_singleton.mp last
      exact noFork c call
  · intro fail setup
    obtain ⟨zero,z,mem,c,n,call,np,nr,value,err⟩ := prior.forkFailed fail setup
    exact ⟨zero,z,List.mem_append_left _ mem,c,n,call,np,nr,value,err⟩
  · intro n kill
    obtain ⟨tid,k,z,mem,c,call,np,nr,a,b,val⟩ := prior.kill n kill
    exact ⟨tid,k,z,List.mem_append_left _ mem,c,call,np,nr,a,b,val⟩

private def postExec (cut : Option (List Edge)) (es : List Edge) (tid : Tid) :=
  (cut.getD es).dropWhile (fun x => !executed x tid)

private def projected (tid : Tid) (source sink : PipeId) (cut : Option (List Edge)) (post : List Edge) :
    Option ChildRun := do
  match post with
  | [] => guard cut.isSome; return ⟨tid,source,sink,none,[]⟩
  | exec :: tail => return ⟨tid,source,sink,some exec.after,tail.filter (childSelected tid)⟩

private theorem projection_at {tr : Trace} {q : Attempt} {tid : Tid} {src dst : PipeId} (t : q.child = some tid) (source : q.pipes[0]? = some src)
    (sink : q.pipes[1]? = some dst) : childProjection tr q =
    let es := attemptEdges tr q
    projected tid src dst (deadlinePrefix tid es) (postExec (deadlinePrefix tid es) es tid) := by
  simp only [childProjection,t,source,sink]
  rfl

private theorem project_tid {tid src sink cut es run} (p : projected tid src sink cut es = some run) :
    run.tid = tid := by
  cases es with
  | nil => cases cut <;> cases p <;> rfl
  | cons e tail => cases p; rfl

private theorem window_child {a b : Trace} {q : Attempt} {tid : Tid} {e : Edge}
    (window : attemptEdges b q = attemptEdges a q ++ [e])
    (child : q.child = some tid) (parent : childSelected tid e = false)
    (noExec : executed e tid = false) (deadline : deadlinePrefix tid (attemptEdges a q ++ [e]) = deadlinePrefix tid (attemptEdges a q)) :
    childProjection b q = childProjection a q ∧
    (∀ run, childProjection b q = some run → run.tid = tid) ∧
    (∀ edge, beforeChild b q tid edge → beforeChild a q tid edge) := by
  let es := attemptEdges a q
  let cut := deadlinePrefix tid es
  have k : deadlinePrefix tid (attemptEdges b q) = cut := window ▸ deadline
  have split : postExec cut (attemptEdges b q) tid = postExec cut es tid ∨
      ∃ x xs, postExec cut es tid = x :: xs ∧ postExec cut (attemptEdges b q) tid = x :: (xs ++ [e]) := by
    cases w : cut with
    | some part => left; rfl
    | none =>
      rw [window]
      exact drop_nonexec _ es e (by simp [noExec])
  have proj : childProjection b q = childProjection a q := by
    cases s₀ : q.pipes[0]? with
    | none => simp [childProjection,child,s₀]
    | some src =>
      cases s₁ : q.pipes[1]? with
      | none => simp [childProjection,child,s₀,s₁]
      | some sink =>
        rw [projection_at child s₀ s₁,projection_at child s₀ s₁]
        change projected _ _ _ _ _ = projected _ _ _ _ _
        rw [k]
        rcases split with same | ⟨x,xs,old,new⟩
        · rw [same]
        · rw [new,old]; simp [projected,List.filter_append,parent]
  refine ⟨proj,?_,?_⟩
  · intro run pr
    cases s₀ : q.pipes[0]? with
    | none => simp [childProjection,child,s₀] at pr
    | some src =>
      cases s₁ : q.pipes[1]? with
      | none => simp [childProjection,child,s₀,s₁] at pr
      | some dst =>
        rw [projection_at child s₀ s₁] at pr
        exact project_tid pr
  · intro x hit
    change between (childSelected tid) ((postExec _ _ tid).drop 1) x at hit ⊢
    rw [k] at hit
    rcases split with same | ⟨y,ys,old,new⟩
    · rw [same] at hit
      exact hit
    · rw [new] at hit
      change between (childSelected tid) ((postExec cut es tid).drop 1) x
      rw [old]
      exact between_last parent hit

private theorem reader_more {a b : Trace} {q sink r e}
    (eqn : attemptEdges b q = attemptEdges a q ++ [e]) (old : OutputReader a q sink r) :
    OutputReader b q sink r := by
  obtain ⟨z,mem,c,bytes,rest⟩ := old.birth
  exact ⟨z,eqn ▸ List.mem_append_left _ mem,c,bytes,rest⟩

private theorem drain_more {a b : Trace} {q run r e} (old : AttemptDrain a q run r)
    (eqn : attemptEdges b q = attemptEdges a q ++ [e]) (empty : sinkRead? r run.sink e = none) :
    AttemptDrain b q run r := by
  have reads : drainReads b q r run.sink = drainReads a q r run.sink := by
    change attemptEdges b q = attemptEdges a q ++ [e] at eqn
    simp [drainReads,eqn,List.zipIdx_append,List.filterMap_append,empty]
  refine ⟨reader_more eqn old.origin,?_,?_,?_,by simpa only [reads] using old.output,
    by simpa only [reads] using old.eof⟩
  · intro z mem answers bytes resumed read
    rw [eqn] at mem
    rcases List.mem_append.mp mem with past | last
    · exact old.resumedRead z past answers bytes resumed read
    · obtain rfl := List.mem_singleton.mp last
      rw [empty] at read
      contradiction
  · intro j chunk mem
    obtain ⟨n,lt,z,c,pos,rest⟩ := old.readsAfterWait j chunk (reads ▸ mem)
    exact ⟨n,lt,z,c,eqn ▸ extended_pos pos,rest⟩
  · rw [eqn,reads]
    exact chain_snoc old.chain _

/-- Transport the attempt history across a parent syscall that leaves the
attempt records and the child's two kernel lookups intact. A read from a
session socket also excludes every pipe sink. -/
theorem attempts_quiet_syscall {m : Model} {a b : Trace} {e : Edge} (src : AttemptRefinement m a)
    (edges : b.edges = a.edges ++ [e]) (attempts : (monitor m b).attempts = (monitor m a).attempts)
    (noFork : ∀ c, e.call = some c → c.tid = pid1 → c.nr ≠ 57)
    (noKill : ∀ c, e.call = some c → c.tid = pid1 → c.nr ≠ 62)
    (noRead : ∀ r sink, sinkRead? r sink e = none)
    (noExec : ∀ tid : Tid, 1 < tid.val → executed e tid = false)
    (parent : ∀ tid : Tid, 1 < tid.val → childSelected tid e = false)
    (events : e.events = []) (tasks : ∀ tid : Tid, 1 < tid.val → e.after.external.task? tid = e.before.external.task? tid)
    (procs : ∀ tid : Tid, 1 < tid.val →
      e.after.external.process? tid.toProcessId = e.before.external.process? tid.toProcessId) :
    AttemptRefinement m b := by
  have win (q : Attempt) : attemptEdges b q = attemptEdges a q ∨ attemptEdges b q = attemptEdges a q ++ [e] := by
    unfold attemptEdges
    rw [edges]
    exact window_append a.edges e (q.beginAt+1) q.finishAt
  have child {j : Nat} {q : Attempt} {tid : Tid} (pos : (monitor m a).attempts[j]? = some q) (t : q.child = some tid) : 1 < tid.val :=
    ((src.processes j q pos).child tid t).1
  have cut (es : List Edge) (tid : Tid) (lo : 1 < tid.val) :=
    deadline_quiet es tid noKill events (tasks tid lo) (procs tid lo)
  constructor
  · intro j q pos sink atSink
    obtain ⟨r,origin⟩ := src.reader j q (attempts ▸ pos) sink atSink
    rcases win q with stable | more
    · exact ⟨r,⟨by simpa only [stable] using origin.birth⟩⟩
    · exact ⟨r,reader_more more origin⟩
  · intro j q pos run pr
    have oldPos : (monitor m a).attempts[j]? = some q := attempts ▸ pos
    rcases win q with stable | more
    · obtain ⟨r,d⟩ := src.drain j q oldPos run (by simpa only [childProjection,stable] using pr)
      exact ⟨r,⟨by simpa only [stable] using d.origin.birth⟩,
        by simpa only [stable] using d.resumedRead, by simpa only [drainReads,stable] using d.readsAfterWait,
        by simpa only [drainReads,stable] using d.chain, by simpa only [drainReads,stable] using d.output,
        by simpa only [drainReads,stable] using d.eof⟩
    · cases t : q.child with
      | none => simp [childProjection,t] at pr
      | some tid =>
        obtain ⟨proj,_,_⟩ := window_child more t (parent tid (child oldPos t)) (noExec tid (child oldPos t)) (cut _ tid (child oldPos t))
        obtain ⟨r,d⟩ := src.drain j q oldPos run (proj ▸ pr)
        exact ⟨r,drain_more d more (noRead _ _)⟩
  · intro j q pos drained run pr
    have oldPos : (monitor m a).attempts[j]? = some q := attempts ▸ pos
    rcases win q with stable | more
    · obtain ⟨r,origin,turns⟩ := src.beforeWaitDrained j q oldPos drained run
        (by simpa only [childProjection,stable] using pr)
      exact ⟨r,⟨by simpa only [stable] using origin.birth⟩, by simpa only [beforeChild,stable] using turns⟩
    · cases t : q.child with
      | none => simp [childProjection,t] at pr
      | some tid =>
        obtain ⟨proj,runTid,past⟩ := window_child more t (parent tid (child oldPos t)) (noExec tid (child oldPos t)) (cut _ tid (child oldPos t))
        obtain ⟨r,origin,turns⟩ := src.beforeWaitDrained j q oldPos drained run (proj ▸ pr)
        refine ⟨r,reader_more more origin,?_⟩
        intro z member actor
        rw [runTid run pr] at member
        exact turns z ((runTid run pr).symm ▸ past z member) actor
  · intro j q pos
    have prior := src.processes j q (attempts ▸ pos)
    rcases win q with stable | more
    · exact stable ▸ prior
    · rw [more]; exact processes_snoc prior noFork

/-- Calls other than read cannot add to the monitored child output. -/
theorem sinkRead_none_of_nr {e : Edge}
    (other : ∀ c, e.call = some c → c.tid = pid1 → c.nr ≠ 0) (reader sink) :
    sinkRead? reader sink e = none := by
  cases obs : e.call with
  | none => simp [sinkRead?,obs]
  | some c =>
    by_cases parent : c.tid = pid1
    · simp [sinkRead?,obs,parent,other c obs parent,guard,bind,Option.bind,failure,Alternative.failure]
    · simp [sinkRead?,obs,parent,guard,bind,Option.bind,failure,Alternative.failure]

/-- Appending a quiet parent instruction or peer-network edge preserves every
attempt's reader, drain, pre-wait history and process provenance. -/
theorem attempts_quiet {m : Model} {a b : Trace} {e : Edge} (src : AttemptRefinement m a)
    (edges : b.edges = a.edges ++ [e]) (attempts : (monitor m b).attempts = (monitor m a).attempts)
    (call : e.call = none) (noExec : ∀ tid, executed e tid = false)
    (parent : ∀ tid : Tid, 1 < tid.val → childSelected tid e = false)
    (events : e.events = []) (tasks : ∀ tid, e.after.external.task? tid = e.before.external.task? tid)
    (procs : ∀ pid, e.after.external.process? pid = e.before.external.process? pid) :
    AttemptRefinement m b := by
  apply attempts_quiet_syscall (e := e) src edges attempts
  · simp [call]
  · simp [call]
  · exact sinkRead_none_of_nr (by simp [call])
  · exact fun tid _ => noExec tid
  · exact parent
  · exact events
  · exact fun tid _ => tasks tid
  · exact fun tid _ => procs tid.toProcessId

/-- Ordinary instructions and REP stores have this kernel frame even when
they change the bytes of a writable private page. -/
theorem attempts_run_backing {h s w i u} (inv : Invariant installed h s w)
    (active : s.external.current = some pid1) {backing : BackingStore}
    (frame : u.external = {s.external with backing}) :
    AttemptRefinement installed (history (h ++ [⟨s,.run i,u,[]⟩])) := by
  let e := Edge.mk s (.run i) u []
  have ev : e.events = [] := rfl
  have call : e.call = none := rfl
  have log : u.external.drivers.nsmRequests = s.external.drivers.nsmRequests := by rw [frame]
  have logAt : e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests := log
  have ns : installed.nsm.observe e = ([],[]) := by
    simp [installed,nsmAPI,logAt,guard,bind,Option.bind,failure,Alternative.failure]
  have same (mon : Monitor) : observe installed mon e = mon := by
    simp [observe,call,ev,ns,Id.run,bind,pure,forIn]
    rfl
  refine attempts_quiet (e := e) inv.endpoint.refined.attempts rfl ?_ call (fun _ => rfl) ?_ ev ?_ ?_
  · change (monAt installed (h ++ [e])).attempts = _
    simp [monAt,monitor,List.foldl_append,same]
  · intro tid lo
    have diff : pid1 ≠ tid := by rintro rfl; contradiction
    simp [childSelected,e,active,diff]
  · intro tid
    change u.external.task? tid = s.external.task? tid
    rw [frame]; rfl
  · intro pid
    change u.external.process? pid = s.external.process? pid
    rw [frame]; rfl

/-- A selected, user-mode PID 1 has no pending syscall return on any
hypothetical reply/resume edge out of this state. -/
theorem user_no_call {s d u es c} (active : gateUser s)
    (call : (Edge.mk s d u es).call = some c) : c.tid ≠ pid1 := by
  obtain ⟨t, found, user⟩ : ∃ t, s.external.task? pid1 = some t ∧ t.phase = .user := by
    cases ht : s.external.task? pid1 with
    | none => have hu := active.2; rw [ht] at hu; contradiction
    | some t =>
      have hu := active.2
      rw [ht] at hu
      cases phase : t.phase <;> simp_all [Task.Phase.isUser]
  have absent : s.external.pendingSyscall? pid1 = none := by
    cases hp : s.external.pendingSyscall? pid1 with
    | none => rfl
    | some p =>
      have same := (TaskAt.lookup p.toTaskAt).symm.trans found
      have phase := p.pending
      rw [Option.some.inj same, user] at phase
      contradiction
  cases d <;> try contradiction
  case reply =>
    simp [Edge.call, active.1, absent] at call
  case resume tid answers =>
    by_cases hp : tid = pid1
    · subst tid
      simp [Edge.call,found,user] at call
    · cases ht : s.external.task? tid with
      | none => simp [Edge.call, ht] at call
      | some t =>
        cases ph : t.phase <;> simp [Edge.call,ht,ph] at call
        subst c
        exact hp

/-- Only the latest edge is new in the interleaving requirement. A PID 1
instruction cannot be a peer running during the saved REP. -/
theorem scrub_run_since {h s u i} (old : Control.ScrubProgress h s)
    (active : s.external.current = some pid1)
    (atStos : ∀ ctx, Control.scrubContext u = some ctx → ctx.RIP.toNat ∈ ReleasePC.stos →
      ∃ start count byte, Control.StosProgress (h ++ [⟨s,.run i,u,[]⟩]) u ctx start count byte)
    (pause : Control.AtPause u → (Control.AtPause s ∨ ∃ e ∈ h, Control.AtPause e.before))
    (terminal : (Control.AtPause s ∨ ∃ e ∈ h, Control.AtPause e.before) →
      Control.filled s ByteScrub.terminal.dst.toNat
        (ByteScrub.terminal.dst.toNat + ByteScrub.terminal.count) 0 →
      Control.filled u ByteScrub.terminal.dst.toNat
        (ByteScrub.terminal.dst.toNat + ByteScrub.terminal.count) 0)
    (guard : Control.PauseGuardCut u → Control.PauseGuard (h ++ [⟨s,.run i,u,[]⟩]) u) :
    Control.ScrubProgress (h ++ [⟨s,.run i,u,[]⟩]) u := by
  let edge := Edge.mk s (.run i) u []
  constructor
  · exact atStos
  · intro pre e tail split peer
    rcases List.eq_nil_or_concat tail with rfl | ⟨prior,last,rfl⟩
    · obtain ⟨rfl, rfl⟩ := List.append_singleton_inj.mp split
      exact (peer i rfl active).elim
    · have decomp : h ++ [edge] = (pre ++ e :: prior) ++ [last] := by
        simpa only [List.concat_eq_append, List.append_assoc, List.cons_append] using split
      exact old.peer pre e prior (List.append_singleton_inj.mp decomp).1 peer
  · intro seen
    suffices prior : Control.AtPause s ∨ ∃ e ∈ h, Control.AtPause e.before from terminal prior (old.terminal prior)
    rcases seen with now | ⟨e, member, atPause⟩
    · exact pause now
    · rcases List.mem_append.mp member with prev | last
      · exact .inr ⟨e, prev, atPause⟩
      · obtain rfl := List.mem_singleton.mp last
        exact .inl atPause

  · exact guard

/-- A history-independent frame for the wiped region is sufficient on a run. -/
theorem scrub_run {h s u i} (old : Control.ScrubProgress h s)
    (active : s.external.current = some pid1)
    (atStos : ∀ ctx, Control.scrubContext u = some ctx → ctx.RIP.toNat ∈ ReleasePC.stos →
      ∃ start count byte, Control.StosProgress (h ++ [⟨s,.run i,u,[]⟩]) u ctx start count byte)
    (pause : Control.AtPause u → (Control.AtPause s ∨ ∃ e ∈ h, Control.AtPause e.before))
    (terminal : Control.filled s ByteScrub.terminal.dst.toNat
        (ByteScrub.terminal.dst.toNat + ByteScrub.terminal.count) 0 →
      Control.filled u ByteScrub.terminal.dst.toNat
        (ByteScrub.terminal.dst.toNat + ByteScrub.terminal.count) 0)
    (guard : Control.PauseGuardCut u → Control.PauseGuard (h ++ [⟨s,.run i,u,[]⟩]) u) :
    Control.ScrubProgress (h ++ [⟨s,.run i,u,[]⟩]) u := by
  exact scrub_run_since old active atStos pause (fun _ => terminal) guard

/-- Program counters at which the wire part of the invariant makes
instruction-specific assertions about PID 1's registers or the latest CALL. -/
def callerWirePCs := [ReleasePC.headerLoop, ReleasePC.headerRead, ReleasePC.bodyLoop, ReleasePC.bodyRead] ++
  ReleasePC.frameWrites ++ (ReleasePC.readRet :: ReleasePC.readChecks) ++ (ReleasePC.writeRet :: ReleasePC.writeChecks)

def wirePCs := [ReleasePC.headerLoop, ReleasePC.headerRead, ReleasePC.bodyLoop, ReleasePC.bodyRead] ++
  ReleasePC.frameWrites ++ ReleasePC.readWrapper ++ ReleasePC.writeWrapper ++
  (ReleasePC.readRet :: ReleasePC.readChecks) ++ (ReleasePC.writeRet :: ReleasePC.writeChecks)

def keySites : List Site := [.attest, .document, .readFrame, .fail]

/-- Preserve the caller-side wire fields using the two successor wrapper cuts
and readback of the retained attestation scalar. -/
private theorem wire_with_wrappers {h : List Edge} {e : Edge} {w v : Cursor}
    (old : WireRefinement installed h e.before w) (active : gateUser e.after)
    (read : ReadWrapperCut installed (h ++ [e]) e.after)
    (write : WriteWrapperCut installed (h ++ [e]) e.after v)
    (off : e.after.RIP.toNat ∉ callerWirePCs)
    (outsideRecord : ¬(ReleasePC.recordScrub ≤ e.after.RIP.toNat ∧ e.after.RIP.toNat ≤ ReleasePC.recordBack))
    (owner : siteAt (h ++ [e]) e.after ∈ keySites → siteAt h e.before ∈ keySites)
    (phase : (monAt installed (h ++ [e])).session.phase = (monAt installed h).session.phase)
    (inputs : rxAt installed (h ++ [e]) = rxAt installed h)
    (scalar : memory e.after pid1 0x451040 32 = memory e.before pid1 0x451040 32) :
    WireRefinement installed (h ++ [e]) e.after v := by
  simp only [callerWirePCs,List.mem_append,not_or] at off
  obtain ⟨pre,wr⟩ := off
  obtain ⟨pre,rd⟩ := pre
  obtain ⟨loops,fw⟩ := pre
  constructor
  · intro hd _ atPc
    cases hd <;> simp_all
  · intro d u es c edge _ called parent
    exact (user_no_call active called parent).elim
  · intro _ atPc
    exact (fw atPc).elim
  · intro d u es c edge _ called parent
    exact (user_no_call active called parent).elim
  · exact read
  · exact write
  · intro _ _ atPc
    exact (rd atPc).elim
  · intro _ _ atPc
    exact (wr atPc).elim
  · exact fun _ lo hi => (outsideRecord ⟨lo,hi⟩).elim
  · intro key site state
    have held := old.attested key (owner site) (phase ▸ state)
    obtain ⟨pre,first,post,raw,doc,split,rawAt,docAt,skAt⟩ := held.atResponse
    refine ⟨⟨pre,first,post ++ [e],raw,doc,by simp [split],rawAt,docAt,skAt⟩,
      inputs ▸ held.derived,held.scalarSize,?_⟩
    simpa only [bytesAt,held.scalarSize,scalar] using held.scalar

/-- At other user instructions only the retained attestation can still be
live. Its origin is an actual edge in the old history. Its current scalar
requires readback of just the 32-byte scalar slot. -/
theorem wire_away {h : List Edge} {e : Edge} {w v : Cursor}
    (old : WireRefinement installed h e.before w) (active : gateUser e.after)
    (off : e.after.RIP.toNat ∉ wirePCs)
    (outsideRecord : ¬(ReleasePC.recordScrub ≤ e.after.RIP.toNat ∧ e.after.RIP.toNat ≤ ReleasePC.recordBack))
    (owner : siteAt (h ++ [e]) e.after ∈ keySites → siteAt h e.before ∈ keySites)
    (phase : (monAt installed (h ++ [e])).session.phase = (monAt installed h).session.phase)
    (inputs : rxAt installed (h ++ [e]) = rxAt installed h)
    (scalar : memory e.after pid1 0x451040 32 = memory e.before pid1 0x451040 32) :
    WireRefinement installed (h ++ [e]) e.after v := by
  have parts : ∀ pc ∈ callerWirePCs ++ ReleasePC.readWrapper ++ ReleasePC.writeWrapper,
      pc ∈ wirePCs := by decide +kernel
  have apart : e.after.RIP.toNat ∉ callerWirePCs ++ ReleasePC.readWrapper ++ ReleasePC.writeWrapper := fun mem => off (parts _ mem)
  simp only [List.mem_append,not_or] at apart
  exact wire_with_wrappers old active (fun _ _ pc => (apart.1.2 pc).elim)
    (fun _ _ pc => (apart.2 pc).elim) apart.1.1 outsideRecord owner phase inputs scalar

/-- No new bytes, entropy, child output or NSM response can appear on an
event-free PID 1 instruction whose NSM log is unchanged. -/
theorem run_observations {h : List Edge} {s u i}
    (active : s.external.current = some pid1) (log : u.external.drivers.nsmRequests = s.external.drivers.nsmRequests) :
    let e := Edge.mk s (.run i) u []
    rxAt installed (h ++ [e]) = rxAt installed h ∧
    monAt installed (h ++ [e]) = {monAt installed h with pos := (monAt installed h).pos + 1} := by
  intro e
  have noCall : e.call = none := rfl
  have actor : e.actor = some pid1 := active
  have events : e.events = [] := rfl
  have ns := nsm_silent (e := e) log
  have same (a : Monitor) : observe installed a e = a := by
    simp [observe, noCall, events, ns, Id.run, bind, pure, forIn]
    rfl
  constructor
  · simp [rxAt,received,List.filterMap_append,noCall,actor,events,ns,bind,Option.bind,guard,failure,Alternative.failure]
  · simp [monAt,monitor,List.foldl_append,same]

/-- Register-only wrapper instructions keep the frame bytes, descriptors,
and stream boundary. Each wrapper supplies the three argument-register
equalities from its evaluated writes. -/
theorem wrapper_frame_run {h s u i} (active : gateUser s) (ext : u.external = s.external)
    (regs : ∀ r ∈ [X86.Syntax.Reg.rdi,.rsi,.rdx], u.regValue r = s.regValue r)
    (owner : siteAt (h ++ [⟨s,.run i,u,[]⟩]) u = siteAt h s) :
    WrapperFrame installed h ⟨s,.run i,u,[]⟩ := by
  obtain ⟨rx,mon⟩ := run_observations (h := h) (i := i) active.1 (congrArg (fun k : KernelData => k.drivers.nsmRequests) ext)
  refine ⟨regs,?_,?_,owner,mon,rx,rfl⟩
  · intro a n; change memory u pid1 a n = memory s pid1 a n; simp only [memory,ext]
  · intro ch old
    change ch.live installed u
    cases s; cases u; cases ext; exact old

private theorem selected_task {s : KernelState} (active : Control.selected s) :
    ∃ t, s.external.task? pid1 = some t ∧ t.phase = .user := by
  have user := active.2
  cases ht : s.external.task? pid1 with
  | none => rw [ht] at user; contradiction
  | some t =>
    refine ⟨t,rfl,?_⟩
    cases ph : t.phase <;> simp_all [Task.Phase.isUser]

/-- The twelve-segment layout supplies the execution reference, measured code
and original text mappings even when a syscall changes other VM mappings. -/
theorem machine_of_layout {h : List Edge} {s : KernelState}
    (layout : Control.ImageLayout h s) (scrub : Control.ScrubProgress h s)
    (frame : Control.DispatcherFrame s) (pages : Control.PrivateWrites s.external)
    (backing : Control.PrivateBacking s)
    (setup : Control.selected s → VM.SyscallSetup s)
    (control : Control.selected s → Control.GateInstruction s ∨ Control.LiveCrypto h s) :
    Control.MachineControl h s := by
  obtain ⟨arg,cfg,choice,space,boot,vm,_,mapped⟩ := layout.source
  have code := Cleanup.gate_code_in_image layout
  refine ⟨fun _ => code, ?_, ?_, ?_, setup, control, scrub, layout, frame, pages, backing⟩
  · intro old cur first last x hx
    rw [boot] at first
    cases Option.some.inj (vm.symm.trans last)
    cases Option.some.inj (first.symm.trans (VM.build_space ..))
    obtain ⟨j,short,addr,_⟩ := Cleanup.gate_text_byte hx
    let seg : Loader.LoadSegment := ⟨5,0x23000,0x400000,0x698f,0x698f,4096⟩
    have present : seg ∈ Qemu.image.loads :=
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    exact addr ▸ (mapped seg present j short).1
  · intro active
    obtain ⟨t,lookup,user⟩ := selected_task active
    have sid := layout.taskSpace t lookup
    obtain ⟨ref,found,same⟩ := userExecution?_of active.1 lookup user (by rw [sid,vm]; rfl)
    exact ⟨ref,found,same ▸ sid⟩
  · intro active
    obtain ⟨t,lookup,_⟩ := selected_task active
    exact VM.codeIn_of_space active.1 lookup (layout.taskSpace t lookup) code

/-- Register-only effects leave the address-space and executable-byte
observations unchanged. The first state of the extended trace is retained. -/
theorem image_no_store {h : List Edge} {e : Edge} (layout : Control.ImageLayout h e.before)
    (ext : e.after.external = e.before.external) : Control.ImageLayout (h ++ [e]) e.after := by
  obtain ⟨arg,cfg,choice,space,boot,vm,size,read⟩ := layout.source
  refine ⟨fun t lookup => layout.taskSpace t (ext ▸ lookup),arg,cfg,choice,space,?_,?_,?_,?_⟩
  · cases h <;> exact boot
  · exact ext ▸ vm
  · exact ext ▸ size
  · exact ext ▸ read

/-- These addresses impose separate cursor, kill, scrub or dispatcher
obligations. The test on a literal successor PC reduces against the census. -/
abbrev MainInterior (pc : Nat) : Prop :=
  pc ∉ wirePCs ∧ ¬(ReleasePC.recordScrub ≤ pc ∧ pc ≤ ReleasePC.recordBack) ∧
  pc ∉ ReleasePC.stos ∧ pc ∉ ReleasePC.pauseLoop ∧
  pc ∉ ReleasePC.killCalls ∧ pc ≠ ReleasePC.killSyscall ∧ 0x400000 ≤ pc ∧ pc < 0x4011a0

theorem dispatcher_main {u : KernelState} (active : Control.selected u)
    (main : u.RIP.toNat < 0x4011b1) : Control.DispatcherFrame u := by
  have captured := Control.activeContext active.1 active.2
  have low (ctx) (found : Control.scrubContext u = some ctx) : ctx.RIP.toNat < 0x4011b1 :=
    Option.some.inj (captured.symm.trans found) ▸ main
  constructor
  · intro ctx found range
    have := low ctx found
    omega
  · intro ctx found range
    have := low ctx found
    rcases range with range | range
    · omega
    · rw [range] at this; contradiction
  · intro ctx found target ret atPC
    have minPC : ∀ row ∈ ReleasePC.cryptoCalls, 0x4011b1 ≤ row.1 := by decide +kernel
    exact (Nat.not_le_of_gt (low ctx found) (minPC _ atPC)).elim
  all_goals
    intro ctx found pc
    have small := low ctx found
    rw [pc] at small
    contradiction

theorem kill_away {h : List Edge} {u : KernelState} (active : gateUser u)
    (offCall : u.RIP.toNat ∉ ReleasePC.killCalls) (offSys : u.RIP.toNat ≠ ReleasePC.killSyscall) :
    KillCut installed h u := by
  obtain ⟨t,lookup,user⟩ := selected_task active
  constructor
  · exact fun _ p => (offCall p).elim
  · exact fun _ p => (offSys p).elim
  · intro task entry f phase
    cases Option.some.inj (lookup.symm.trans f)
    rcases phase with sys | ⟨reason, blocked⟩ <;> simp_all

/-- An ordinary instruction may update backing bytes. Its control-flow and
history frames depend on the post-store layout and on preserving an observed
terminal wipe, if one has occurred. -/
theorem backing_with_wire {h s w i u backing} (inv : Invariant installed h s w)
    (active : gateUser s) (step : Engine.step P s (.run i) = .next u [])
    (store : u.external = {s.external with backing})
    (extent : s.external.backing.nextPage ≤ u.external.backing.nextPage)
    (layout : Control.ImageLayout (h ++ [⟨s,.run i,u,[]⟩]) u)
    (terminal : (Control.AtPause s ∨ ∃ e ∈ h, Control.AtPause e.before) →
      Control.filled s ByteScrub.terminal.dst.toNat (ByteScrub.terminal.dst.toNat + ByteScrub.terminal.count) 0 →
      Control.filled u ByteScrub.terminal.dst.toNat (ByteScrub.terminal.dst.toNat + ByteScrub.terminal.count) 0)
    (fixed : X86Proofs.fixedPart u = X86Proofs.fixedPart s)
    (next : Control.GateInstruction u)
    (stos : u.RIP.toNat ∉ ReleasePC.stos) (pause : u.RIP.toNat ∉ ReleasePC.pauseLoop)
    (kills : u.RIP.toNat ∉ ReleasePC.killCalls) (sys : u.RIP.toNat ≠ ReleasePC.killSyscall)
    (dispatcher : Control.DispatcherFrame u)
    (child : ∀ tid, outstandingChild h = some tid → ChildWindow u.RIP.toNat)
    (wire : WireRefinement installed (h ++ [⟨s,.run i,u,[]⟩]) u w) :
    Reached installed (h ++ [⟨s,.run i,u,[]⟩]) u ∧
      Refinement installed (h ++ [⟨s,.run i,u,[]⟩]) u w := by
  let e := Edge.mk s (.run i) u []
  have active' : gateUser u := by rw [gateUser,store]; exact active
  have ctx := Control.activeContext active'.1 active'.2
  have original := inv.endpoint.refined
  have scrub : Control.ScrubProgress (h ++ [e]) u := by
    apply scrub_run_since original.machine.scrub active.1
    · intro c found member
      cases Option.some.inj (ctx.symm.trans found)
      exact (stos member).elim
    · rintro ⟨c,found,member⟩
      cases Option.some.inj (ctx.symm.trans found)
      exact (pause member).elim
    · exact terminal
    · rintro (⟨r,found,atCut⟩ | ⟨t,entry,found,ph,_⟩)
      · cases Option.some.inj (ctx.symm.trans found)
        rcases atCut with rep | loop
        · exact (stos (by change u.RIP.toNat ∈ _; change u.RIP = _ at rep; rw [rep]; decide)).elim
        · exact (pause loop).elim
      · have live := active'.2
        simp only [found,Option.any_some] at live
        rcases ph with ph | ph <;> simp [ph,Task.Phase.isUser] at live
  have machine := machine_of_layout layout scrub dispatcher
    (by rw [store]; exact ⟨original.machine.privateWrites.anonymous,original.machine.privateWrites.disjoint⟩)
    (original.machine.backingPages.of_frame (by rw [store]; rfl) extent)
    (fun _ => (original.machine.syscall active).of_fixedPart fixed) (fun _ => Or.inl next)
  refine ⟨inv.reached.snoc step,fun _ => wire,attempts_run_backing (i := i) inv active.1 store,
    machine,kill_away active' kills sys,?_⟩
  · apply original.lifetime.advance (e := e) (by rfl)
    · intro t member
      simpa only [e,store] using member
    · intro p member
      simpa only [e,store] using member
    · exact fun tid prior _ _ => child tid prior

private theorem registers_with_wire {h s w i u} (inv : Invariant installed h s w)
    (active : gateUser s) (step : Engine.step P s (.run i) = .next u [])
    (ext : u.external = s.external)
    (fixed : X86Proofs.fixedPart u = X86Proofs.fixedPart s)
    (next : Control.GateInstruction u)
    (stos : u.RIP.toNat ∉ ReleasePC.stos) (pause : u.RIP.toNat ∉ ReleasePC.pauseLoop)
    (kills : u.RIP.toNat ∉ ReleasePC.killCalls) (sys : u.RIP.toNat ≠ ReleasePC.killSyscall)
    (dispatcher : Control.DispatcherFrame u)
    (child : ∀ tid, outstandingChild h = some tid → ChildWindow u.RIP.toNat)
    (wire : WireRefinement installed (h ++ [⟨s,.run i,u,[]⟩]) u w) :
    Reached installed (h ++ [⟨s,.run i,u,[]⟩]) u ∧
      Refinement installed (h ++ [⟨s,.run i,u,[]⟩]) u w := by
  apply backing_with_wire (backing := s.external.backing) inv active step ext
    (by rw [ext]; exact Nat.le_refl _) (image_no_store inv.endpoint.refined.machine.images ext)
    _ fixed next stos pause kills sys dispatcher child wire
  intro _ fill
  simpa only [Control.filled,Control.gateByte,ext] using fill

private theorem registers_away {h s w i u} (inv : Invariant installed h s w) (nonempty : h ≠ [])
    (active : gateUser s) (step : Engine.step P s (.run i) = .next u [])
    (ext : u.external = s.external)
    (fixed : X86Proofs.fixedPart u = X86Proofs.fixedPart s)
    (next : Control.GateInstruction u) (off : u.RIP.toNat ∉ wirePCs)
    (range : ¬(ReleasePC.recordScrub ≤ u.RIP.toNat ∧ u.RIP.toNat ≤ ReleasePC.recordBack))
    (stos : u.RIP.toNat ∉ ReleasePC.stos) (pause : u.RIP.toNat ∉ ReleasePC.pauseLoop)
    (kills : u.RIP.toNat ∉ ReleasePC.killCalls) (sys : u.RIP.toNat ≠ ReleasePC.killSyscall)
    (dispatcher : Control.DispatcherFrame u)
    (child : ∀ tid, outstandingChild h = some tid → ChildWindow u.RIP.toNat)
    (sameSite : enterSite u = none) :
    Reached installed (h ++ [⟨s,.run i,u,[]⟩]) u ∧
      Refinement installed (h ++ [⟨s,.run i,u,[]⟩]) u w := by
  let e := Edge.mk s (.run i) u []
  have user : gateUser u := by simpa only [gateUser,ext] using active
  obtain ⟨rx,mon⟩ := run_observations (h := h) (i := i) active.1 (congrArg (fun k : KernelData => k.drivers.nsmRequests) ext)
  have owner : siteAt (h ++ [e]) u = siteAt h s := by simp [siteAt,sameSite,List.foldl_append,e]
  apply registers_with_wire inv active step ext fixed next stos pause kills sys dispatcher child
  exact wire_away (e := e) (inv.endpoint.refined.wire nonempty) user off range (owner ▸ id)
    (by rw [mon]) rx (by simp only [e,memory,ext])

/-- Register instructions inside the read and write wrappers can change EAX and
scratch registers. The measured successor stays in the same wrapper, preserves
the three arguments, and has its own lifted instruction guard. -/
theorem wrapper_registers {h s w i u} (inv : Invariant installed h s w) (hist : h ≠ [])
    (active : gateUser s) (step : Engine.step P s (.run i) = .next u [])
    (ext : u.external = s.external) (fixed : X86Proofs.fixedPart u = X86Proofs.fixedPart s)
    (args : ∀ r ∈ [X86.Syntax.Reg.rdi,.rsi,.rdx], u.regValue r = s.regValue r)
    (next : Control.GateInstruction u)
    (wrappers : (s.RIP.toNat ∈ ReleasePC.readWrapper ∧ u.RIP.toNat ∈ ReleasePC.readWrapper) ∨
      (s.RIP.toNat ∈ ReleasePC.writeWrapper ∧ u.RIP.toNat ∈ ReleasePC.writeWrapper)) :
    Reached installed (h ++ [⟨s,.run i,u,[]⟩]) u ∧ Refinement installed (h ++ [⟨s,.run i,u,[]⟩]) u w := by
  let e := Edge.mk s (.run i) u []
  have user : gateUser u := by simpa only [gateUser,ext] using active
  have split : ∀ pc ∈ ReleasePC.readWrapper, pc ∉ ReleasePC.writeWrapper := by decide +kernel
  have readPC (to : u.RIP.toNat ∈ ReleasePC.readWrapper) : s.RIP.toNat ∈ ReleasePC.readWrapper := by
    rcases wrappers with pair|pair
    · exact pair.1
    · exact (split _ to pair.2).elim
  have writePC (to : u.RIP.toNat ∈ ReleasePC.writeWrapper) : s.RIP.toNat ∈ ReleasePC.writeWrapper := by
    rcases wrappers with pair|pair
    · exact (split _ pair.2 to).elim
    · exact pair.1
  let all := ReleasePC.readWrapper ++ ReleasePC.writeWrapper
  have both : s.RIP.toNat ∈ all ∧ u.RIP.toNat ∈ all := by
    rcases wrappers with p|p
    · exact ⟨List.mem_append_left _ p.1,List.mem_append_left _ p.2⟩
    · exact ⟨List.mem_append_right _ p.1,List.mem_append_right _ p.2⟩
  have bounds : ∀ pc ∈ all, pc ∉ callerWirePCs ∧ pc ∉ ReleasePC.headerRead :: ReleasePC.bodyRead :: ReleasePC.frameWrites ∧
      pc ∉ ReleasePC.stos ∧ pc ∉ ReleasePC.pauseLoop ∧ pc ∉ ReleasePC.killCalls ∧ pc ≠ ReleasePC.killSyscall ∧
      ¬(ReleasePC.recordScrub ≤ pc ∧ pc ≤ ReleasePC.recordBack) ∧ 0x400000 ≤ pc ∧ pc < 0x4011a0 := by decide +kernel
  obtain ⟨off,_,stos,pause,kills,sys,range,lo,hi⟩ := bounds _ both.2
  have nenter : enterSite u = none := by
    have pos := both.2
    simp [all,ReleasePC.writeWrapper] at pos
    rcases pos with a|a|a|a|a|a|a|a|a|a <;> simp only [enterSite,user.1,user.2,a] <;> rfl
  have owner : siteAt (h ++ [e]) u = siteAt h s := by simp [siteAt,nenter,List.foldl_append,e]
  have frame := wrapper_frame_run (i := i) active ext args owner
  have fresh := fun (_ : gateUser s) (_ : ∃ k, e.decision = .run k) => (bounds _ both.1).2.1
  have early (issued : Edge) : wireSyscallEntry issued e = false := by
    obtain ⟨t,get,mode⟩ := selected_task user
    simp [wireSyscallEntry,e,get,mode,Task.Phase.syscallEntry?]
  have wire := inv.endpoint.refined.wire hist
  apply registers_with_wire inv active step ext fixed next stos pause kills sys
    (dispatcher_main user (by omega)) (fun _ _ => Or.inl ⟨lo,hi⟩)
  exact wire_with_wrappers wire user (wire.readWrapper.advance frame (fun _ => active) readPC fresh early)
    (wire.writeWrapper.advance frame (fun _ => active) writePC fresh early) off range (owner ▸ id)
    (by rw [frame.mon]) frame.inputs (frame.bytes _ _)

/-- An ordinary instruction in gate_main, including a direct or indirect jump
to an interior PC. Its evaluated write list determines the kernel frame. The
site supplies the next instruction's guard. -/
theorem ordinary_registers {h s w i u} (inv : Invariant installed h s w) (nonempty : h ≠ [])
    (active : gateUser s) (step : Engine.step P s (.run i) = .next u [])
    {effect : KernelState → X86Proofs.Effect}
    (exactWrites : u.external =
      (X86Proofs.applyWrites s (effect (LinuxUserProofs.attemptState s i.bits)).writes).external)
    (registers : ∀ write ∈ (effect (LinuxUserProofs.attemptState s i.bits)).writes, write.component.isMem = false)
    (fixed : X86Proofs.fixedPart u = X86Proofs.fixedPart s)
    (next : Control.GateInstruction u) (interior : MainInterior u.RIP.toNat)
    (sameSite : enterSite u = none) :
    Reached installed (h ++ [⟨s,.run i,u,[]⟩]) u ∧
      Refinement installed (h ++ [⟨s,.run i,u,[]⟩]) u w := by
  have ext := exactWrites.trans (X86Proofs.applyWrites_external_of_noMem _ s registers)
  have active' : gateUser u := by simpa only [gateUser,ext] using active
  obtain ⟨off,range,stos,pause,kills,sys,lo,hi⟩ := interior
  exact registers_away inv nonempty active step ext fixed next off range stos pause kills sys
    (dispatcher_main active' (by omega)) (fun _ _ => Or.inl ⟨lo,hi⟩) sameSite

/-- All six destinations of the indexed JMP in gate_phase, read from the
read-only segment of the release ELF. -/
def phaseTarget (i : Fin 6) : Nat := Spec.Gate.gateElf.readLE (0x2a078 + 8*i.val) 8

/-- A reply issued against the selected parent pending on this entry must
observe this entry's syscall number. A resume for a different task keeps its
own TID, and the unblocked parent has no resume observation. -/
theorem pending_reply {s d u es c task entry} (cur : s.external.current = some pid1)
    (lookup : s.external.task? pid1 = some task) (phase : task.phase = .syscall entry)
    (call : (Edge.mk s d u es).call = some c) (who : c.tid = pid1) :
    (∃ answers, d = .reply answers) ∧ c.nr = (Engine.syscallNumber entry.context).toNat ∧
      c.args = Engine.syscallArguments entry.context := by
  cases d <;> try contradiction
  case reply =>
    obtain ⟨ref,pending,_,ctx⟩ := pendingSyscall?_of cur lookup phase
    simp [Edge.call,cur,pending] at call
    subst c
    exact ⟨⟨_,rfl⟩,ctx ▸ rfl,ctx ▸ rfl⟩
  case resume tid answers =>
    by_cases parent : tid = pid1
    · subst tid; simp [Edge.call,lookup,phase] at call
    · cases ht : s.external.task? tid with
      | none => simp [Edge.call,ht] at call
      | some t =>
        cases ph : t.phase <;> simp [Edge.call,ht,ph] at call
        subst c
        contradiction

abbrev InitialRead (m : Model) (h : List Edge) (e : Edge) (c : Call) : Prop :=
  ∃ pre issued, ∃ (p : ReadPart), ∃ base copied ch,
    LastWireCall h pre issued m.vsock ∧ issued.before.RIP.toNat = p.pc ∧
    ReadCursor m h e.before p base copied ∧ SessionFd.call ch m e c ∧
    base = (match p with | .header => (issued.before.regValue .rsp).toNat + 8 | .body .. => 0x4510c0) ∧
    c.args.arg2.toNat = base + copied.size ∧ c.args.arg3.toNat = p.capacity - copied.size

abbrev InitialSend (m : Model) (h : List Edge) (e : Edge) (c : Call) (w : Cursor) : Prop :=
  ∃ pre issued old ch f next b j, PendingSend m h e c w pre issued old ch f next b j

/-- Construct the saved-syscall refinement. Pause supplies its terminal guard and
kill supplies its active target and signal on the pending state. -/
theorem syscall_entry_with_target {h s w i u task entry} (inv : Invariant installed h s w)
    (nonempty : h ≠ []) (active : gateUser s) (oldTask : s.external.task? pid1 = some task)
    (step : Engine.step P s (.run i) = .next u [])
    (frame : u.external = s.external.setTask pid1 {task with phase := .syscall entry})
    (pauseGuard : Engine.syscallNumber entry.context = 34 → Control.PauseGuard (h ++ [⟨s,.run i,u,[]⟩]) u)
    (kill : (Engine.syscallNumber entry.context).toNat = 62 →
      ActiveKillTarget installed (h ++ [⟨s,.run i,u,[]⟩]) u (Engine.syscallArguments entry.context).arg1 ∧
        (Engine.syscallArguments entry.context).arg2 = 9)
    (read : ∀ answers v es c, siteAt h s = .readFrame → c.tid = pid1 → c.nr = 0 →
      c.nr = (Engine.syscallNumber entry.context).toNat → c.args = Engine.syscallArguments entry.context →
      InitialRead installed (h ++ [⟨s,.run i,u,[]⟩]) ⟨u,.reply answers,v,es⟩ c)
    (write : ∀ answers v es c, (siteAt h s).writes → c.tid = pid1 → c.nr = 1 →
      c.nr = (Engine.syscallNumber entry.context).toNat → c.args = Engine.syscallArguments entry.context →
      InitialSend installed (h ++ [⟨s,.run i,u,[]⟩]) ⟨u,.reply answers,v,es⟩ c w) :
    Reached installed (h ++ [⟨s,.run i,u,[]⟩]) u ∧
      Refinement installed (h ++ [⟨s,.run i,u,[]⟩]) u w := by
  let e := Edge.mk s (.run i) u []
  let newer := {task with phase := Task.Phase.syscall entry}
  have actual : u.external.task? pid1 = some newer := by rw [frame]; simp [task?_setTask,newer]
  have cur : u.external.current = some pid1 := by rw [frame]; exact active.1
  have usr : (u.external.task? pid1).any (fun t => t.phase.isUser) = false := by rw [actual]; rfl
  have inactive : ¬ gateUser u := fun a => Bool.noConfusion (a.2.symm.trans usr)
  have context : Control.scrubContext u = none := by simp [Control.scrubContext,actual,newer]
  have readback (a n : Nat) : memory u pid1 a n = memory s pid1 a n := by
    unfold memory
    rw [actual,oldTask,frame]
    rfl
  have byte (a : Nat) : Control.gateByte u a = Control.gateByte s a := by
    unfold Control.gateByte
    rw [actual,oldTask,frame]
    rfl
  have log : u.external.drivers.nsmRequests = s.external.drivers.nsmRequests := by rw [frame]; rfl
  obtain ⟨inputs,mon⟩ := run_observations (h := h) (i := i) active.1 log
  have owner : siteAt (h ++ [e]) u = siteAt h s := by
    have noEnter : enterSite u = none := by simp [enterSite,usr]
    simp [siteAt,noEnter,List.foldl_append,e]
  let old := inv.endpoint.refined
  have layout : Control.ImageLayout (h ++ [e]) u := by
    obtain ⟨arg,cfg,choice,space,boot,vm,size,maps⟩ := old.machine.images.source
    refine ⟨?_,arg,cfg,choice,space,?_,?_,?_,?_⟩
    · intro t found
      cases Option.some.inj (actual.symm.trans found)
      exact old.machine.images.taskSpace task oldTask
    · cases h <;> exact boot
    all_goals rw [frame]; first | exact vm | exact size | exact maps
  have scrub : Control.ScrubProgress (h ++ [e]) u := by
    apply scrub_run old.machine.scrub active.1
    · intro c found; rw [context] at found; contradiction
    · rintro ⟨c,found,_⟩; rw [context] at found; contradiction
    · intro fill x lo hi
      rw [byte]
      exact fill x lo hi
    · rintro (⟨_,found,_⟩ | ⟨t,saved,get,phase,num⟩)
      · rw [context] at found; contradiction
      · rw [← Option.some.inj (actual.symm.trans get)] at phase
        rcases phase with eq | blocked
        · change Task.Phase.syscall entry = .syscall saved at eq
          rw [← Task.Phase.syscall.inj eq] at num
          exact pauseGuard num
        · contradiction
  have dispatch : Control.DispatcherFrame u := by
    constructor <;> intro c found <;> rw [context] at found <;> contradiction
  have machine := machine_of_layout layout scrub dispatch
    (show Control.PrivateWrites u.external by rw [frame]; exact ⟨old.machine.privateWrites.anonymous,old.machine.privateWrites.disjoint⟩)
    (old.machine.backingPages.of_frame (by rw [frame]; rfl) (by rw [frame]; exact Nat.le_refl _))
    (fun impossible => (inactive impossible).elim) (fun impossible => (inactive impossible).elim)
  have life : ChildLifetime (h ++ [e]) u := by
    apply old.lifetime.advance (e := e) rfl
    · intro tid member
      change tid ∈ u.external.tasks at member
      rw [frame,KernelData.setTask,Std.TreeMap.mem_insert] at member
      rcases member with same | keep
      · cases Std.LawfulEqCmp.eq_of_compare same
        apply Std.TreeMap.mem_iff_isSome_getElem?.mpr
        change (s.external.task? pid1).isSome = true
        rw [oldTask]; rfl
      · exact keep
    · intro p mem
      change p ∈ u.external.processes at mem
      rw [frame] at mem
      exact mem
    · exact fun _ _ _ user => (Bool.noConfusion (user.symm.trans usr))
  have attempts : AttemptRefinement installed (history (h ++ [e])) := by
    apply attempts_quiet_syscall (e := e) old.attempts rfl
    · change (monAt installed (h ++ [e])).attempts = _; rw [mon]
    · intro c f; contradiction
    · intro c f; contradiction
    · exact sinkRead_none_of_nr (by intro c f; contradiction)
    · exact fun _ _ => rfl
    · intro tid gt
      have ne : pid1 ≠ tid := by rintro rfl; contradiction
      simp [childSelected,e,active.1,ne]
    · rfl
    · intro tid gt
      have ne : pid1 ≠ tid := by rintro rfl; contradiction
      change u.external.task? tid = s.external.task? tid
      rw [frame]; simp [task?_setTask,ne]
    · intro tid _
      change u.external.process? _ = _
      rw [frame]; rfl
  refine ⟨inv.reached.snoc step,fun _ => ?_,attempts,machine,?_,life⟩
  · constructor
    · exact fun _ user => (inactive user).elim
    · intro d v es c edge site called who nr
      obtain ⟨⟨answers,rfl⟩,number,args⟩ := pending_reply cur actual rfl called who
      exact read answers v es c (owner ▸ site) who nr number args
    · exact fun user => (inactive user).elim
    · intro d v es c edge site called who nr
      obtain ⟨⟨answers,rfl⟩,number,args⟩ := pending_reply cur actual rfl called who
      exact write answers v es c (owner ▸ site) who nr number args
    · exact fun user => (inactive user).elim
    · exact fun user => (inactive user).elim
    · exact fun user => (inactive user).elim
    · exact fun user => (inactive user).elim
    · exact fun user => (inactive user).elim
    · intro key site state
      rw [owner] at site
      rw [mon] at state
      have held := (old.wire nonempty).attested _ site state
      obtain ⟨pre,z,post,raw,doc,split,seen,docAt,keyAt⟩ := held.atResponse
      exact ⟨⟨pre,z,post ++ [e],raw,doc,by simp [split,e],seen,docAt,keyAt⟩,
        inputs ▸ held.derived,held.scalarSize,by simpa only [bytesAt,readback] using held.scalar⟩
  · constructor
    · exact fun user => (inactive user).elim
    · exact fun user => (inactive user).elim
    · intro t ctx lookup ph nr
      cases Option.some.inj (actual.symm.trans lookup)
      rcases ph with f | ⟨_,f⟩
      · cases Task.Phase.syscall.inj f
        exact kill nr
      · contradiction

/-- Construct the saved-syscall refinement. A caller entering pause supplies
its terminal guard on the pending state. -/
theorem syscall_entry_guarded {h s w i u task entry} (inv : Invariant installed h s w)
    (nonempty : h ≠ []) (active : gateUser s) (oldTask : s.external.task? pid1 = some task)
    (step : Engine.step P s (.run i) = .next u [])
    (frame : u.external = s.external.setTask pid1 {task with phase := .syscall entry})
    (pauseGuard : Engine.syscallNumber entry.context = 34 → Control.PauseGuard (h ++ [⟨s,.run i,u,[]⟩]) u)
    (noKill : (Engine.syscallNumber entry.context).toNat ≠ 62)
    (read : ∀ answers v es c, siteAt h s = .readFrame → c.tid = pid1 → c.nr = 0 →
      c.nr = (Engine.syscallNumber entry.context).toNat → c.args = Engine.syscallArguments entry.context →
      InitialRead installed (h ++ [⟨s,.run i,u,[]⟩]) ⟨u,.reply answers,v,es⟩ c)
    (write : ∀ answers v es c, (siteAt h s).writes → c.tid = pid1 → c.nr = 1 →
      c.nr = (Engine.syscallNumber entry.context).toNat → c.args = Engine.syscallArguments entry.context →
      InitialSend installed (h ++ [⟨s,.run i,u,[]⟩]) ⟨u,.reply answers,v,es⟩ c w) :
    Reached installed (h ++ [⟨s,.run i,u,[]⟩]) u ∧
      Refinement installed (h ++ [⟨s,.run i,u,[]⟩]) u w := by
  exact syscall_entry_with_target inv nonempty active oldTask step frame pauseGuard
    (fun nr => (noKill nr).elim) read write

/-- A syscall other than pause or kill carries the terminal and signal cuts
through entry directly from its saved number. -/
theorem syscall_entry {h s w i u task entry} (inv : Invariant installed h s w)
    (nonempty : h ≠ []) (active : gateUser s) (oldTask : s.external.task? pid1 = some task)
    (step : Engine.step P s (.run i) = .next u [])
    (frame : u.external = s.external.setTask pid1 {task with phase := .syscall entry})
    (noPause : (Engine.syscallNumber entry.context).toNat ≠ 34)
    (noKill : (Engine.syscallNumber entry.context).toNat ≠ 62)
    (read : ∀ answers v es c, siteAt h s = .readFrame → c.tid = pid1 → c.nr = 0 →
      c.nr = (Engine.syscallNumber entry.context).toNat → c.args = Engine.syscallArguments entry.context →
      InitialRead installed (h ++ [⟨s,.run i,u,[]⟩]) ⟨u,.reply answers,v,es⟩ c)
    (write : ∀ answers v es c, (siteAt h s).writes → c.tid = pid1 → c.nr = 1 →
      c.nr = (Engine.syscallNumber entry.context).toNat → c.args = Engine.syscallArguments entry.context →
      InitialSend installed (h ++ [⟨s,.run i,u,[]⟩]) ⟨u,.reply answers,v,es⟩ c w) :
    Reached installed (h ++ [⟨s,.run i,u,[]⟩]) u ∧
      Refinement installed (h ++ [⟨s,.run i,u,[]⟩]) u w := by
  exact syscall_entry_guarded inv nonempty active oldTask step frame
    (fun nr => (noPause (congrArg BitVec.toNat nr)).elim) noKill read write

/-- A non-wire syscall discharges the two initial-reply cuts by its number. -/
theorem syscall_entry_other {h s w i u task entry} (inv : Invariant installed h s w)
    (nonempty : h ≠ []) (active : gateUser s) (oldTask : s.external.task? pid1 = some task)
    (step : Engine.step P s (.run i) = .next u [])
    (frame : u.external = s.external.setTask pid1 {task with phase := .syscall entry})
    (other : (Engine.syscallNumber entry.context).toNat ∉ [0,1,34,62]) :
    Reached installed (h ++ [⟨s,.run i,u,[]⟩]) u ∧
      Refinement installed (h ++ [⟨s,.run i,u,[]⟩]) u w := by
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at other
  apply syscall_entry inv nonempty active oldTask step frame other.2.2.1 other.2.2.2
  · intro _ _ _ _ _ _ nr saved _
    exact (other.1 (saved.symm.trans nr)).elim
  · intro _ _ _ _ _ _ nr saved _
    exact (other.2.1 (saved.symm.trans nr)).elim

end ProvableZdr.Gate.Proof.Successor
