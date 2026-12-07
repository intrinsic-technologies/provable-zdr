import ProvableZdr.Gate.Proof.Pid1Prov.ForkCloseSample
import ProvableZdr.Gate.Proof.Pid1Prov.PrepSource
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.NoChild.PrepFailWalk
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Marker.Close

/-! # The status pipe at the pending fork

At a pending PID-1 fork, the active attempt's status pipe (`pipes[2]`) is empty
(`statusEmpty_at_pendingFork`), from `StatusEmptyAtClose` at the input close.

The decomposition of the history at the pending fork is a copy of the main proof's
`Pid1Prov.forkChannels_with_writer_of_table`: the input close `close`, after which every edge is
call-free or the measured clock reply, and the record at the fork has the close's pipes. The queue
survives the close (`close_reply_queued`) and the later edges (`Pid1Prov.pipeObservations_along`).
-/

namespace ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Marker
open Spec Spec.Gate LinuxUser CallSetup Census.Prov Contracts.Reply Pid1Prov

/-- At a pending PID-1 fork the active attempt's status pipe is empty. -/
theorem statusEmpty_at_pendingFork (facts : NoChild.Facts) (walk : StatusEmptyAtClose)
    {h s w} (inv : Invariant installed h s w) {call : KernelData.PendingSyscall s.external pid1}
    (pending : s.external.pendingSyscall? pid1 = some call)
    (nr : Engine.syscallNumber call.entry.context = 57) {i : Nat} {q : Spec.Gate.Attempt} {id2 : PipeId}
    (active : (monAt installed h).active = some i) (record : (monAt installed h).attempts[i]? = some q)
    (status : q.pipes[2]? = some id2) : Llama2c.pipeBytes s id2 = [] := by
  have src := facts inv
  have stages : PreparationHistory h := preparationHistory_of_source inv src
  -- Copy (Pid1Prov/ForkCloseSample.lean, `forkChannels_with_writer_of_table`).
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
      phClose,qClose,size,_,phase,rec,pipes,_,closed,quietClose⟩ :=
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
  -- The record at the fork is the close's record.
  obtain rfl : i = j := Option.some.inj (active.symm.trans (activeEq.trans act))
  have sameQ := Option.some.inj (record.symm.trans finalRec)
  have slot : oldQ.pipes[2]? = some id2 := by
    rw [← pipes]; rw [sameQ] at status; exact status
  -- Empty at the pending close, after the close, and at the fork.
  obtain ⟨cv,closeArch⟩ := inv.prefix preClose.length close (by simp [observerCut])
  have closeInv : Invariant installed preClose close.before cv := by simpa [observerCut] using closeArch
  have before := walk closeInv head fcont pend keys i oldQ id2 phClose qClose slot
  obtain ⟨⟨mi,_⟩,_⟩ := src.past observerCut
  obtain ⟨run,path⟩ := last_segment (e := close) (observerCut ▸ inv.reached)
  have after := close_reply_queued closeInv mi pend (choice ▸ run) before
  have atEnd : h = (preClose ++ [close]) ++ (bodyClose ++ afterRead) := by simpa using observerCut
  have eq := pipeObservations_along (atEnd ▸ inv) (atEnd ▸ src) (atEnd ▸ noKid)
    (fun x mem => (List.mem_append.mp mem).elim (fun hit => .inl (quietClose x hit).1) (restSteps x))
    close.after path
  rw [pipeBytes_queued, queued_of_pipes (congrArg (·.1) eq)]
  exact after

end ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Marker
