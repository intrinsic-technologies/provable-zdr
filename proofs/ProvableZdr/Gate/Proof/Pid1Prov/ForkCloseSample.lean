import ProvableZdr.Gate.Proof.Pid1Prov.PrepCloseChannels
import ProvableZdr.Gate.Proof.Pid1Prov.ForkPipeClose
import ProvableZdr.Gate.Proof.Pid1Prov.ForkPipeFrame
import ProvableZdr.Gate.Proof.Pid1Prov.ForkMonitorSource

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser CallSetup Census.Prov Contracts.Reply

/-- Sample the very record whose input was closed. Both monitor branches record
the same time, pipes, and empty child slot. -/
private theorem sampleClosed {pre r w keys i q v} (inv : Invariant installed pre r.before w)
    (seen : ClockReplyValue r 0) (sample : timespec r.after 0x447bb0 = some v)
    (phase : (monAt installed pre).session.phase = .starting keys i)
    (record : (monAt installed pre).attempts[i]? = some q) (full : q.pipes.size = 3) (closed : q.inputClosed = true) :
    (monAt installed (pre ++ [r])).active = some i ∧
    (monAt installed (pre ++ [r])).attempts[i]? = some {q with t := some v, parentFailed := q.setupFailed} ∧
    q.child = none ∧
    (q.setupFailed = false → ¬ DeadlinesOverflowAt v →
      ∃ kill reply, (monAt installed (pre ++ [r])).session.phase = .forking keys i kill reply) := by
  obtain ⟨saved,a,choice,_,arg,ptr,empty,clock,ns⟩ := seen
  have eq : r = ⟨r.before,.reply a,r.after,[]⟩ := by cases r; simp_all
  have call : (Edge.mk r.before (.reply a) r.after []).call =
      some ⟨pid1,228,Engine.syscallArguments saved.entry.context,some 0⟩ := by rw [← eq]; exact clock
  obtain ⟨_,active,q₀,atOld,child,_⟩ := Launch.monAt_starting_invariants inv.endpoint.monitor phase
  obtain rfl := Option.some.inj (atOld.symm.trans record)
  obtain ⟨_,kept,_,_,_,bad | ⟨actual,read,err | ok⟩⟩ :=
    (privconst% ProvableZdr.Gate.Contracts.Launch.DeadlinesSite ProvableZdr.Gate.Proof.Launch.clock_observe_eq)
      (v := 0) inv (call := saved) call arg ns phase active record (fun _ => ⟨full,closed⟩)
  · rw [ptr,sample] at bad; cases bad.1
  · exact (err.1 rfl).elim
  rw [ptr,sample] at read
  cases Option.some.inj read
  rw [← eq] at kept ok
  refine ⟨kept,?_,child,?_⟩
  · rw [ok.2.2,(privconst% ProvableZdr.Gate.Contracts.Launch.DeadlinesSite ProvableZdr.Gate.Proof.Launch.array_getElem?_modify)]
    simp only [ite_true,record,Option.map_some]
  · intro good safe
    have someTimes : (requestDeadlines v (monAt installed pre).session.lifetimeMs).isSome := by
      rw [Launch.monAt_lifetimeMs]
      cases times : requestDeadlines v 500000 with
      | none => exact (safe ((requestDeadlines_overflow v).mp times)).elim
      | some => rfl
    obtain ⟨⟨kill,reply⟩,times⟩ := Option.isSome_iff_exists.mp someTimes
    refine ⟨kill,reply,?_⟩
    rw [ok.2.1,good]
    change (Spec.Gate.step _ (.startTime v)).phase = _
    rw [Contracts.Attempt.step_eq_advance,Contracts.Attempt.advance_start_some phase times]
    · rfl
    · rw [Contracts.Attempt.advance_start_some phase times]; rfl

private theorem closedThrough {h s w pre close tail answers input fd keys i q}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (cut : h = pre ++ close :: tail)
    (choice : close.decision = .reply answers) (pend : Launch.PendingPipeClose input fd close.before)
    (phase : (monAt installed pre).session.phase = .starting keys i)
    (record : (monAt installed pre).attempts[i]? = some q) (first : q.pipes[0]? = some input)
    (child : outstandingChild h = none) (steps : ∀ e ∈ tail, e.call = none ∨ ClockReplyValue e 0) :
    s.external.pipeHasWriter input = false := by
  obtain ⟨v,old⟩ := inv.prefix pre.length close (by simp [cut])
  have prior : Invariant installed pre close.before v := by simpa [cut] using old
  obtain ⟨⟨mi,_⟩,_⟩ := src.past cut
  obtain ⟨run,path⟩ := last_segment (e := close) (cut ▸ inv.reached)
  have atEnd : h = (pre ++ [close]) ++ tail := by simpa using cut
  have valid := Launch.monAt_valid_prefix installed (pre ++ [close]) tail (atEnd ▸ inv.endpoint.monitor)
  have gone := (inputClose_lastWriter_of_table prior mi pend phase record first (choice ▸ run)
    (by cases close; subst_vars; exact valid)).2.2
  have eq := pipeObservations_along (atEnd ▸ inv) (atEnd ▸ src) (atEnd ▸ child) steps close.after path
  exact (congrArg (fun view => view.2.2 input) eq).trans gone

/-- At a pending PID-1 fork the three pipe identities, closed input, sampled time,
and empty child slot all belong to the authenticated request of the active attempt. -/
theorem forkChannels_with_writer_of_table {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (stages : PreparationHistory h) {call : KernelData.PendingSyscall s.external pid1}
    (pending : s.external.pendingSyscall? pid1 = some call) (nr : Engine.syscallNumber call.entry.context = 57) :
    ∃ i q input output status req weights v, (monAt installed h).active = some i ∧
      (monAt installed h).attempts[i]? = some q ∧ q.pipes[0]? = some input ∧ q.pipes[1]? = some output ∧
      q.pipes[2]? = some status ∧ ChildFds.ForkRequest h i req weights ∧
      q.t = some v ∧ q.child = none ∧ q.inputClosed = true ∧ s.external.pipeHasWriter input = false ∧
      (q.setupFailed = false → ¬ DeadlinesOverflowAt v →
        ∃ keys kill reply, (monAt installed h).session.phase = .forking keys i kill reply) := by
  obtain ⟨pre,r,mid,origin,tail,v,cut,caller,seen,_,clear,_,sample,_,quiet⟩ :=
    clockDeadlineFromCaller_at_pendingFork inv src pending nr
  obtain ⟨front,push,body,entered,sel,pc,_,regs,beforeQuiet⟩ := caller
  have whole : h = front ++ push :: (body ++ r :: (mid ++ origin :: tail)) := by simp [cut,entered]
  obtain ⟨⟨_,prior⟩,facts,chain⟩ :=
    (privconst% ProvableZdr.Gate.Proof.Pid1Prov.PrepPipeFlag ProvableZdr.Gate.Proof.Pid1Prov.prefixInputs) inv src stages whole
  obtain ⟨start,read,delay,split,on,ip,_,⟨r13,_⟩,loaded⟩ :=
    configReads_at_clockCall prior facts.extra.transfers ⟨_,Control.activeContext sel.1 sel.2,pc⟩
  have flag := (congrArg Prod.fst regs).trans r13
  obtain ⟨⟨_,old⟩,source,history⟩ :=
    (privconst% ProvableZdr.Gate.Proof.Pid1Prov.PrepPipeFlag ProvableZdr.Gate.Proof.Pid1Prov.prefixInputs) prior facts chain split
  obtain ⟨f,_,preClose,close,bodyClose,answers,keys,i,oldQ,q,input,fd,closeCut,_,choice,_,pend,phClose,qClose,size,first,phase,rec,pipes,_,closed,quietClose⟩ :=
    closedInput_at_config_of_table old source history ⟨_,Control.activeContext on.1 on.2,ip⟩ (flag ▸ clear)
  let through := read :: (delay ++ push :: body)
  have prefixSplit : pre = start ++ through := by simp [through,entered,split]
  have silent (e : Edge) (atE : e ∈ through) : e.call = none ∧ e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests := by
    change e ∈ (read :: delay) ++ push :: body at atE
    exact (List.mem_append.mp atE).elim (loaded e) (beforeQuiet e)
  obtain ⟨⟨_,atReply⟩,_,_⟩ :=
    (privconst% ProvableZdr.Gate.Proof.Pid1Prov.PrepPipeFlag ProvableZdr.Gate.Proof.Pid1Prov.prefixInputs) inv src stages cut
  obtain ⟨ss,aa,_⟩ := quietMonitor (prefixSplit ▸ atReply.endpoint.monitor) silent
  rw [← prefixSplit] at ss aa
  have full : q.pipes.size = 3 := pipes ▸ size
  obtain ⟨act,record,noChild,phaseAfter⟩ := sampleClosed atReply seen sample (ss ▸ phase) (aa ▸ rec) full closed
  have suffix : h = (pre ++ [r]) ++ (mid ++ origin :: tail) := by simpa using cut
  obtain ⟨session,attempts,active⟩ := quietMonitor (suffix ▸ inv.endpoint.monitor) quiet
  rw [← suffix] at session attempts active
  have finalRec := attempts ▸ record
  have pos : i < (cutMon h).attempts.size := (Array.getElem?_eq_some_iff.mp finalRec).1
  obtain ⟨ghost,keys',cs,consumed,witness,kw,afterLoad,afterWeights,weights,loaded',loop,⟨req,path⟩,_⟩ :=
    (monInv_all h).2 i pos
  let afterRead := through ++ r :: (mid ++ origin :: tail)
  have restCut : h = start ++ afterRead := by simp [afterRead,cut,prefixSplit]
  have restSteps (x : Edge) (mem : x ∈ afterRead) : x.call = none ∨ ClockReplyValue x 0 := by
    rcases List.mem_append.mp mem with earlier | later
    · exact .inl (silent x earlier).1
    · exact (List.mem_cons.mp later).elim (fun eq => .inr (eq ▸ seen)) (fun hit => .inl (quiet x hit).1)
  have noChildYet : outstandingChild start = none := by
    cases kid : outstandingChild start with
    | none => rfl
    | some tid =>
      have window := old.endpoint.refined.lifetime.parent tid kid on.1 on.2
      rw [ip] at window
      exact ((by decide : ¬ ChildWindow 0x4036ab) window).elim
  have noKid : outstandingChild h = none := restCut ▸ (outstandingChild_along_clock restSteps start).trans noChildYet
  have observerCut : h = preClose ++ close :: (bodyClose ++ afterRead) := by simp [restCut,closeCut]
  have gone := closedThrough inv src observerCut choice pend phClose qClose first noKid
    (fun x mem => (List.mem_append.mp mem).elim (fun hit => .inl (quietClose x hit).1) (restSteps x))
  refine ⟨i,_,input,q.pipes[1]'(by omega),q.pipes[2]'(by omega),req,weights,v,active.trans act,finalRec,
    pipes ▸ first,Array.getElem?_eq_getElem (show 1 < q.pipes.size by omega),Array.getElem?_eq_getElem (show 2 < q.pipes.size by omega),
    ⟨ghost,keys',cs,kw,afterLoad,afterWeights,consumed,witness,loaded',loop,path⟩,rfl,noChild,closed,gone,?_⟩
  intro good safe
  obtain ⟨kill,reply,ph⟩ := phaseAfter good safe
  exact ⟨keys,kill,reply,session ▸ ph⟩

/-- At a pending PID-1 fork the three pipe identities, closed input, sampled time,
and empty child slot all belong to the authenticated request of the active attempt. -/
theorem forkChannels_from_close_of_table {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (stages : PreparationHistory h) {call : KernelData.PendingSyscall s.external pid1}
    (pending : s.external.pendingSyscall? pid1 = some call) (nr : Engine.syscallNumber call.entry.context = 57) :
    ∃ i q input output status req weights v, (monAt installed h).active = some i ∧
      (monAt installed h).attempts[i]? = some q ∧ q.pipes[0]? = some input ∧ q.pipes[1]? = some output ∧
      q.pipes[2]? = some status ∧ ChildFds.ForkRequest h i req weights ∧
      q.t = some v ∧ q.child = none ∧ q.inputClosed = true ∧
      (q.setupFailed = false → ¬ DeadlinesOverflowAt v →
        ∃ keys kill reply, (monAt installed h).session.phase = .forking keys i kill reply) := by
  obtain ⟨i,q,input,output,status,req,weights,v,active,record,one,two,three,request,sample,child,closed,_,phase⟩ :=
    forkChannels_with_writer_of_table inv src stages pending nr
  exact ⟨i,q,input,output,status,req,weights,v,active,record,one,two,three,request,sample,child,closed,phase⟩

end ProvableZdr.Gate.Proof.Pid1Prov
