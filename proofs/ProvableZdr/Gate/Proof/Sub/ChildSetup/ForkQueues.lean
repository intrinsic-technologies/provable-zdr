import ProvableZdr.Gate.Proof.Pid1Prov.PrepFork
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Marker.Close

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup
open Spec Spec.Gate LinuxUser CallSetup Census.Prov Contracts.Reply Pid1Prov

/-- The input close, the active attempt that issued it, and the physical pipes
carried across the later clock call to the pending fork. -/
structure InputCloseAt (h : List Edge) (s : KernelState) (i : Nat) (q : Spec.Gate.Attempt)
    (pre : List Edge) (close : Edge) (tail : List Edge) (answers : List Syscalls.Answer)
    (f : CallFrame) (input : PipeId) (fd : Nat) (keys : Keys) (old : Spec.Gate.Attempt) : Prop where
  split : h = pre ++ close :: tail
  head : (callStack pre).head? = some f
  caller : f.continuation = 0x40340e
  decision : close.decision = .reply answers
  pending : Launch.PendingPipeClose input fd close.before
  phase : (monAt installed pre).session.phase = .starting keys i
  record : (monAt installed pre).attempts[i]? = some old
  first : old.pipes[0]? = some input
  size : old.pipes.size = 3
  pipes : q.pipes = old.pipes
  flag : q.setupFailed = old.setupFailed
  observed : pipeObservations s.external = pipeObservations close.after.external

/-- Recover the close cut from the preparation clock and its saved caller.
The same monitor record supplies the identities for all three queues. -/
theorem inputClose_at_fork {h s w i q} (inv : Invariant installed h s w) (src : SourceFacts h s)
    {call : KernelData.PendingSyscall s.external pid1} (pending : s.external.pendingSyscall? pid1 = some call)
    (nr : Engine.syscallNumber call.entry.context = 57)
    (active : (monAt installed h).active = some i) (record : (monAt installed h).attempts[i]? = some q) :
    ∃ pre close tail answers f input fd keys old, InputCloseAt h s i q pre close tail answers f input fd keys old := by
  have stages : PreparationHistory h := preparationHistory_of_source inv src
  -- The same clock and close cuts used by Pid1Prov.forkChannels_with_writer_of_table.
  obtain ⟨pre,r,mid,origin,tail,v,cut,caller,seen,_,clear,_,sample,_,quiet⟩ :=
    clockDeadlineFromCaller_at_pendingFork inv src pending nr
  obtain ⟨front,push,body,entered,sel,pc,_,regs,beforeQuiet⟩ := caller
  have whole : h = front ++ push :: (body ++ r :: (mid ++ origin :: tail)) := by simp [cut,entered]
  obtain ⟨⟨_,prior⟩,facts',chain⟩ :=
    (privconst% ProvableZdr.Gate.Proof.Pid1Prov.PrepPipeFlag ProvableZdr.Gate.Proof.Pid1Prov.prefixInputs) inv src stages whole
  obtain ⟨start,read,delay,split,on,ip,_,⟨r13,_⟩,loaded⟩ :=
    configReads_at_clockCall prior facts'.extra.transfers ⟨_,Control.activeContext sel.1 sel.2,pc⟩
  have flag := (congrArg Prod.fst regs).trans r13
  obtain ⟨⟨_,old⟩,source,history⟩ :=
    (privconst% ProvableZdr.Gate.Proof.Pid1Prov.PrepPipeFlag ProvableZdr.Gate.Proof.Pid1Prov.prefixInputs) prior facts' chain split
  obtain ⟨f,fcont,preClose,close,bodyClose,answers,keys,j,oldQ,q',input,fd,closeCut,head,choice,_,pend,
      phClose,qClose,size,first,phase,rec,pipes,flagAtClose,closed,quietClose⟩ :=
    closedInput_at_config_of_table old source history ⟨_,Control.activeContext on.1 on.2,ip⟩ (flag ▸ clear)
  let through := read :: (delay ++ push :: body)
  have prefixSplit : pre = start ++ through := by simp [through,entered,split]
  have silent (e : Edge) (atE : e ∈ through) :
      e.call = none ∧ e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests := by
    change e ∈ (read :: delay) ++ push :: body at atE
    exact (List.mem_append.mp atE).elim (loaded e) (beforeQuiet e)
  obtain ⟨⟨_,atReply⟩,_,_⟩ :=
    (privconst% ProvableZdr.Gate.Proof.Pid1Prov.PrepPipeFlag ProvableZdr.Gate.Proof.Pid1Prov.prefixInputs) inv src stages cut
  obtain ⟨ss,aa,_⟩ := quietMonitor (prefixSplit ▸ atReply.endpoint.monitor) silent
  rw [← prefixSplit] at ss aa
  have full : q'.pipes.size = 3 := pipes ▸ size
  obtain ⟨act,recAfter,_,_⟩ :=
    (privconst% ProvableZdr.Gate.Proof.Pid1Prov.ForkCloseSample ProvableZdr.Gate.Proof.Pid1Prov.sampleClosed)
      atReply seen sample (ss ▸ phase) (aa ▸ rec) full closed
  have suffix : h = (pre ++ [r]) ++ (mid ++ origin :: tail) := by simpa using cut
  obtain ⟨_,attempts,activeEq⟩ := quietMonitor (suffix ▸ inv.endpoint.monitor) quiet
  rw [← suffix] at attempts activeEq
  have finalRec := attempts ▸ recAfter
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
  have noKid : outstandingChild h = none :=
    restCut ▸ (outstandingChild_along_clock restSteps start).trans noChildYet
  have observerCut : h = preClose ++ close :: (bodyClose ++ afterRead) := by simp [restCut,closeCut]
  cases Option.some.inj (active.symm.trans (activeEq.trans act))
  cases Option.some.inj (record.symm.trans finalRec)
  obtain ⟨_,path⟩ := last_segment (e := close) (observerCut ▸ inv.reached)
  have atEnd : h = (preClose ++ [close]) ++ (bodyClose ++ afterRead) := by simpa using observerCut
  have eq := pipeObservations_along (atEnd ▸ inv) (atEnd ▸ src) (atEnd ▸ noKid)
    (fun x mem => (List.mem_append.mp mem).elim (fun hit => .inl (quietClose x hit).1) (restSteps x))
    close.after path
  exact ⟨preClose,close,bodyClose ++ afterRead,answers,f,input,fd,keys,oldQ,
    observerCut,head,fcont,choice,pend,phClose,qClose,first,size,pipes,flagAtClose,eq⟩

theorem InputCloseAt.empty {h s i q pre close tail answers f input fd keys old id w}
    (cut : InputCloseAt h s i q pre close tail answers f input fd keys old)
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (empty : Llama2c.pipeBytes close.before id = []) : Llama2c.pipeBytes s id = [] := by
  obtain ⟨v,archive⟩ := inv.prefix pre.length close (by simp [cut.split])
  have prior : Invariant installed pre close.before v := by simpa [cut.split] using archive
  have ran := (last_segment (e := close) (cut.split ▸ inv.reached)).1
  have kept := Pid1OpenSites.Marker.close_reply_queued prior (src.past cut.split).1.1
    cut.pending (cut.decision ▸ ran) empty
  exact (Pid1OpenSites.Marker.queued_of_pipes (congrArg (·.1) cut.observed) id).trans kept

end ProvableZdr.Gate.Proof.Sub.ChildSetup
