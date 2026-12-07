import ProvableZdr.Gate.Proof.Sub.ExecIsolation.KillOffset
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.NoChild.Phase
import ProvableZdr.Gate.Proof.Pid1Prov.ForkSampledAttempt
import ProvableZdr.Gate.Proof.Sub.Kept.OfInv

namespace ProvableZdr.Gate.Proof.Sub.SealSite
open Spec Spec.Gate LinuxUser LinuxUserProofs CryptoBridge CallSetup Census Census.Prov Receive Sub.Kept
open Sub.Pid1OpenSites

/-- Recover the observed clock reply at its own continuation, including the
caller's configuration registers, its sample bytes, and the silent return. -/
private theorem clockReply_atContinuation {h s w time} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (on : Control.selected s) (ip : s.RIP = 0x4036e0)
    (nonnegative : (s.regValue .rax).msb = false) (valid : timespec s 0x447bb0 = some time) :
    ∃ pre reply rest, h = pre ++ reply :: rest ∧ Pid1Prov.ClockPreparationCaller pre s ∧
      Pid1Prov.ClockReplyValue reply 0 ∧ timespec reply.after 0x447bb0 = some time ∧
      ∀ e ∈ rest, e.call = none ∧ e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests := by
  have episode := (Pid1Prov.clockEpisode_at_continuation inv src.past
    ⟨_,Control.activeContext on.1 on.2,ip⟩).2
  obtain ⟨pre,push,body,ret,tail,cut,pushPC,pushSel,pushRun,pushCall,pushNsm,solo,entered,span,issue,⟨i,decision⟩,sel,_,afterRet,views⟩ :=
    Pid1Prov.clockInvocation_at_continuation inv episode
  let atRet := pre ++ push :: body
  have split : h = atRet ++ ret :: tail := by simp [atRet,cut]
  obtain ⟨v,arch⟩ := inv.prefix atRet.length ret (by simp [split])
  have before : Invariant installed atRet ret.before v := by simpa [split] using arch
  obtain ⟨pushStep,inside⟩ := last_segment (e := push) before.reached
  have pushRegs : clockCallerRegisters push.after = clockCallerRegisters push.before := by
    obtain ⟨v,arch⟩ := inv.prefix pre.length push (by simp [cut])
    have prior : Invariant installed pre push.before v := by simpa [cut] using arch
    obtain ⟨j,chosen⟩ := pushRun
    have callLen : gateCallLength push.before.RIP.toNat = some 5 := by rw [pushPC]; decide +kernel
    obtain ⟨row,_,ip,_⟩ := gateCallSite_of_length callLen
    have same := row.register prior.endpoint.refined.machine pushSel ip (chosen ▸ pushStep)
    exact Prod.ext (same 13 (by decide)) (same 5 (by decide))
  have supply (e : Edge) (mem : e ∈ body) : ∃ pre c, Invariant installed pre e.before c ∧ SourceFacts pre e.before := by
    obtain ⟨early,late,part⟩ := List.append_of_mem mem
    let prefixH := pre ++ push :: early
    have placed : h = prefixH ++ e :: (late ++ ret :: tail) := by simp [prefixH,cut,part]
    obtain ⟨c,prior⟩ := inv_split inv placed
    exact ⟨prefixH,c,prior,Sub.Pid1OpenSites.NoChild.sourceFacts_at src placed⟩
  obtain ⟨bodyRegs,b,reply,endBody,val,part,quietBefore,observed,result,saved,retPC,sample,quiet⟩ :=
    Pid1Prov.clockFrameWithCaller_before_matchedRet inside span supply solo entered issue
  obtain ⟨step,path⟩ := last_segment (e := ret) (split ▸ inv.reached)
  obtain ⟨rax,retRegs,ext⟩ := (privconst% ProvableZdr.Gate.Proof.Pid1Prov.ForkClockSuccess
    ProvableZdr.Gate.Proof.Pid1Prov.retValue) before sel retPC (decision ▸ step)
  obtain ⟨reg,passive,clock⟩ := (privconst% ProvableZdr.Gate.Proof.Pid1Prov.ForkClockSuccess
    ProvableZdr.Gate.Proof.Pid1Prov.passiveClockState) path views
  have eq := reg.trans (rax.trans saved)
  have unchanged : timespec ret.after 0x447bb0 = timespec ret.before 0x447bb0 := by
    simp only [timespec,memory,ext]
  have zero : val = 0 := by
    rcases result with ok | bad
    · exact ok
    · rw [eq,bad] at nonnegative; contradiction
  rw [zero] at observed
  have prepPrefix : Pid1Prov.ClockPreparationCaller (pre ++ push :: b) s :=
    ⟨pre,push,b,rfl,pushSel,pushPC,pushRun,passive.trans (retRegs.trans (bodyRegs.trans pushRegs)),fun e mem =>
      (List.mem_cons.mp mem).elim (fun eq => eq ▸ ⟨pushCall,pushNsm⟩) (quietBefore e)⟩
  refine ⟨pre ++ push :: b,reply,endBody ++ ret :: tail,by simp [cut,part],prepPrefix,observed,
    (clock.trans (unchanged.trans sample)).symm.trans valid,?_⟩
  intro e mem
  rcases List.mem_append.mp mem with inner | later
  · exact quiet _ inner
  rcases List.mem_cons.mp later with rfl | later
  · exact ⟨by change (Edge.mk e.before e.decision e.after e.events).call = none; rw [decision]; rfl,
      congrArg (fun k : KernelData => k.drivers.nsmRequests) ext⟩
  exact afterRet e later

/-- The successful clock call sets the active attempt's sample to the returned
word and preserves the caller's configured 500200-millisecond offset. -/
theorem sampledClockAtContinuation (spill : SlotCalls.OutputSpill) {h s w time}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP = 0x4036e0)
    (nonnegative : (s.regValue .rax).msb = false) (valid : timespec s 0x447bb0 = some time) :
    (∃ i q, (monAt installed h).active = some i ∧ (monAt installed h).attempts[i]? = some q ∧ q.t = some time) ∧
      s.regValue .rbp = 500200 := by
  obtain ⟨pre,reply,rest,split,caller,seen,sample,quiet⟩ := clockReply_atContinuation inv src sel pc nonnegative valid
  obtain ⟨front,push,body,cut,on,ip,_,regs,priorQuiet⟩ := caller
  have whole : h = front ++ push :: (body ++ reply :: rest) := by simp [cut,split]
  obtain ⟨_,atPush⟩ := inv_split inv whole
  obtain ⟨_,atReply⟩ := inv_split inv split
  have pushFacts := Sub.Pid1OpenSites.NoChild.sourceFacts_at src whole
  constructor
  · obtain ⟨keys,i,phase,ready⟩ := (Pid1Prov.prepClockEntry_of_source atPush pushFacts on ip).starting
    obtain ⟨sess,attempts,_⟩ := Pid1Prov.quietMonitor (cut ▸ atReply.endpoint.monitor) priorQuiet
    rw [← cut] at sess attempts
    have start : Launch.StartingPost pre := ⟨keys,i,sess ▸ phase,fun q atQ => ready q (attempts ▸ atQ)⟩
    obtain ⟨call,ans,decision,_,arg,ptr,empty,clock,ns⟩ := seen
    have edge : reply = ⟨reply.before,.reply ans,reply.after,reply.events⟩ := by cases reply; simp_all
    have observed : (Edge.mk reply.before (.reply ans) reply.after reply.events).call =
        some ⟨pid1,228,Engine.syscallArguments call.entry.context,some 0⟩ := by rw [← edge]; exact clock
    obtain ⟨j,q,active,record,timeEq,_⟩ := (privconst% ProvableZdr.Gate.Proof.Pid1Prov.ForkSampledAttempt
      ProvableZdr.Gate.Proof.Pid1Prov.recorded) atReply call observed empty arg ptr ns sample start
    rw [← edge] at active record
    have cut' : h = (pre ++ [reply]) ++ rest := by simpa using split
    obtain ⟨_,eqAttempts,eqActive⟩ := Pid1Prov.quietMonitor (cut' ▸ inv.endpoint.monitor) quiet
    rw [← cut'] at eqAttempts eqActive
    exact ⟨j,q,eqActive.trans active,eqAttempts ▸ record,timeEq⟩
  · obtain ⟨preR,read,delay,seen,onR,readPC,_,⟨_,offsetEq⟩,_⟩ :=
      configReads_at_clockCall atPush pushFacts.extra.transfers ⟨_,Control.activeContext on.1 on.2,ip⟩
    obtain ⟨_,atRead⟩ := inv_split atPush seen
    have readFacts := Sub.Pid1OpenSites.NoChild.sourceFacts_at pushFacts seen
    have keptBp : s.regValue .rbp = configuredReplyOffset read.before := (congrArg Prod.snd regs).trans offsetEq
    obtain ⟨ptr0,spillPre,save,_,_,splitS,selS,pcS,_,_,_,word⟩ :=
      Pid1Prov.configWords_at_read_of_table atRead readFacts (Pid1Prov.preparationHistory_of_source atRead readFacts) onR readPC
    obtain ⟨_,atSpill⟩ := inv_split atRead splitS
    rw [keptBp,configuredReplyOffset,ptr0]
    exact word.trans (ExecIsolation.ConfigWord.replyOffsetAtSpill_of_spill spill atSpill selS pcS)

end ProvableZdr.Gate.Proof.Sub.SealSite
