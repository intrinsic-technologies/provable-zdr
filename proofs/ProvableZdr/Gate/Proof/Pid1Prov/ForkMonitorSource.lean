import ProvableZdr.Gate.Proof.Pid1Prov.ForkClockSuccess
import ProvableZdr.Gate.Proof.Pid1Prov.ForkMonitor
import ProvableZdr.Gate.Proof.Pid1Prov.ForkSampledAttempt
import ProvableZdr.Gate.Census.Prov.ClockConfig

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser CallSetup Census.Prov X86 X86Proofs X86.UserProcess

/-- At this clock-reply source, the active attempt has no recorded preparation error. -/
def ActiveSetupPassed (pre : List Edge) : Prop :=
  ∀ i q, (monAt installed pre).active = some i → (monAt installed pre).attempts[i]? = some q → q.setupFailed = false

private theorem afterSample {pre s w answers u v} (inv : Invariant installed pre s w)
    (call : KernelData.PendingSyscall s.external pid1)
    (seen : (Edge.mk s (.reply answers) u []).call = some ⟨pid1,228,Engine.syscallArguments call.entry.context,some 0⟩)
    (arg : (Engine.syscallArguments call.entry.context).arg1 = 1)
    (ptr : (Engine.syscallArguments call.entry.context).arg2 = 0x447bb0)
    (silent : u.external.drivers.nsmRequests = s.external.drivers.nsmRequests)
    (sample : timespec u 0x447bb0 = some v) (start : Launch.StartingPost pre)
    (good : ActiveSetupPassed pre)
    (times : requestDeadlines v 500000 = some (v+499700000000,v+500200000000)) :
    ∃ i input output status, ForkMonitor (pre ++ [⟨s,.reply answers,u,[]⟩]) i input output status := by
  obtain ⟨keys,i,phase,ready⟩ := start
  obtain ⟨_,active,q,atQ,_⟩ := Launch.monAt_starting_invariants inv.endpoint.monitor phase
  have ok := good i q active atQ
  obtain ⟨full,closed⟩ := ready q atQ ok
  have inPipe := Array.getElem?_eq_getElem (show 0 < q.pipes.size by omega)
  have outPipe := Array.getElem?_eq_getElem (show 1 < q.pipes.size by omega)
  have stPipe := Array.getElem?_eq_getElem (show 2 < q.pipes.size by omega)
  refine ⟨i,_,_,_,forkMonitor_after_clock_of_table (kill := v+499700000000) (reply := v+500200000000) inv call seen arg silent phase atQ ok full closed
    inPipe outPipe stPipe (ptr ▸ sample) ?_⟩
  rw [Launch.monAt_lifetimeMs]; exact times

/-- The three pipe IDs, authenticated request and weights, and the pre-reply monitor
fields all refer to one active attempt. The two remaining checks pertain to the actual
clock invocation, its configured reply offset and its preparation status. -/
private theorem fromClockCaller {h s w} (inv : Invariant installed h s w)
    (src : SourceFacts h s) {call : KernelData.PendingSyscall s.external pid1}
    (pending : s.external.pendingSyscall? pid1 = some call) (nr : Engine.syscallNumber call.entry.context = 57) :
    ∃ pre reply mid, ∃ (origin : Edge), ∃ tail v, h = pre ++ reply :: (mid ++ origin :: tail) ∧
      ClockPreparationCaller pre origin.before ∧ ClockReplyValue reply 0 ∧ timespec reply.after 0x447bb0 = some v ∧
      origin.before.RIP = 0x4036e0 ∧ (origin.before.regValue .r13).extractLsb' 0 8 = 0 ∧
      (Launch.StartingPost pre → ActiveSetupPassed pre → origin.before.regValue .rbp = 500200 →
        ∃ i input output status req weights, ForkMonitor h i input output status ∧
          ChildFds.ForkRequest h i req weights) := by
  obtain ⟨pre,r,mid,origin,tail,v,cut,entered,observed,pc,prep,_,sample,deadline,quiet⟩ :=
    clockDeadlineFromCaller_at_pendingFork inv src pending nr
  refine ⟨pre,r,mid,origin,tail,v,cut,entered,observed,sample,pc,prep,?_⟩
  intro start ok offset
  obtain ⟨w0,arch⟩ := inv.prefix pre.length r (by simp [cut])
  have old : Invariant installed pre r.before w0 := by simpa [cut] using arch
  obtain ⟨saved,answers,decision,_,arg,ptr,empty,clock,ns⟩ := observed
  have edge : r = ⟨r.before,.reply answers,r.after,[]⟩ := by cases r; simp_all
  have seen : (Edge.mk r.before (.reply answers) r.after []).call =
      some ⟨pid1,228,Engine.syscallArguments saved.entry.context,some 0⟩ := by rw [← edge]; exact clock
  obtain ⟨i,input,output,status,record⟩ := afterSample old saved seen arg ptr ns sample start ok (deadline.configured offset)
  rw [← edge] at record
  have split : h = (pre ++ [r]) ++ (mid ++ origin :: tail) := by simpa using cut
  have final : ForkMonitor h i input output status := split ▸ record.along quiet (split ▸ inv.endpoint.monitor)
  obtain ⟨req,weights,same,_⟩ := forkMonitor_request_and_close_of_table final
  exact ⟨i,input,output,status,req,weights,final,same⟩

/-- The monitor obligations and two physical words are all at one earlier source,
the instruction that reads the spilled CONFIG pointer. The release tested R13B from
this very source before issuing the fork. -/
theorem monitorChannels_at_fork_of_table {h s w} (inv : Invariant installed h s w)
    (src : SourceFacts h s) {call : KernelData.PendingSyscall s.external pid1}
    (pending : s.external.pendingSyscall? pid1 = some call) (nr : Engine.syscallNumber call.entry.context = 57) :
    ∃ pre read tail, h = pre ++ read :: tail ∧ Control.selected read.before ∧ read.before.RIP = 0x4036ab ∧
      (∃ i, read.decision = .run i) ∧ (read.before.regValue .r13).extractLsb' 0 8 = 0 ∧
      (Launch.StartingPost pre → ActiveSetupPassed pre → configPointer read.before = 0x44e008 →
        memLoad read.before.external 0x44e038 64 = 500200 →
        ∃ i input output status req weights q keys kill reply,
          (monAt installed h).active = some i ∧ (monAt installed h).attempts[i]? = some q ∧
          (monAt installed h).session.phase = .forking keys i kill reply ∧ q.t.isSome = true ∧ q.child = none ∧
          q.pipes[0]? = some input ∧ q.pipes[1]? = some output ∧ q.pipes[2]? = some status ∧
          ChildFds.ForkRequest h i req weights) := by
  obtain ⟨samplePre,r,mid,origin,last,_,split,caller,_,_,_,clear,finish⟩ := fromClockCaller inv src pending nr
  obtain ⟨front,push,setup,entered,sel,pc,_,regs,beforeQuiet⟩ := caller
  have whole : h = front ++ push :: (setup ++ r :: (mid ++ origin :: last)) := by simp [split,entered]
  obtain ⟨v,archive⟩ := inv.prefix front.length push (by simp [whole])
  have prior : Invariant installed front push.before v := by simpa [whole] using archive
  obtain ⟨pre,read,delay,seen,on,readPC,run,⟨r13,offset⟩,loaded⟩ :=
    configReads_at_clockCall prior (src.past whole).1.2.transfers ⟨_,Control.activeContext sel.1 sel.2,pc⟩
  have flag : origin.before.regValue .r13 = read.before.regValue .r13 := (congrArg Prod.fst regs).trans r13
  let afterRead := delay ++ push :: setup
  have prefixSplit : samplePre = pre ++ read :: afterRead := by simp [afterRead,entered,seen]
  let rest := r :: (mid ++ origin :: last)
  have allEdges : h = pre ++ read :: (afterRead ++ rest) := by simp [rest,split,prefixSplit]
  refine ⟨pre,read,afterRead ++ rest,allEdges,on,readPC,run,flag ▸ clear,?_⟩
  intro starting passed pointer word
  have offsetValue : origin.before.regValue .rbp = 500200 := by
    have kept : origin.before.regValue .rbp = configuredReplyOffset read.before := (congrArg Prod.snd regs).trans offset
    rw [kept,configuredReplyOffset,pointer]; exact word
  have valid : (monAt installed (pre ++ read :: afterRead)).valid = true :=
    Launch.monAt_valid_prefix _ _ rest (by simpa [allEdges] using inv.endpoint.monitor)
  have quiet (e : Edge) (mem : e ∈ read :: afterRead) : e.call = none ∧ e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests := by
    change e ∈ (read :: delay) ++ push :: setup at mem
    exact (List.mem_append.mp mem).elim (loaded e) (beforeQuiet e)
  obtain ⟨session,attempts,active⟩ :=
    quietMonitor valid quiet
  rw [← prefixSplit] at session attempts active
  have atSample : Launch.StartingPost samplePre := by unfold Launch.StartingPost; rw [session,attempts]; exact starting
  have clean : ActiveSetupPassed samplePre := by unfold ActiveSetupPassed; rw [active,attempts]; exact passed
  obtain ⟨i,input,output,status,req,weights,monitor,request⟩ := finish atSample clean offsetValue
  obtain ⟨keys,kill,reply,q,phase,active,record,t,child,_,pipes⟩ := monitor.record
  exact ⟨i,input,output,status,req,weights,q,keys,kill,reply,active,record,phase,t,child,pipes.1,pipes.2.1,pipes.2.2,request⟩

end ProvableZdr.Gate.Proof.Pid1Prov
