import ProvableZdr.Gate.Proof.Sub.SealSite.PlainDrainWords
import ProvableZdr.Gate.Proof.Sub.SealSite.PlainJoinExits

namespace ProvableZdr.Gate.Proof.Sub.SealSite.Plain
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs CallSetup Census
open Sub.Kept Pid1OpenSites.Launch

private def markerReads : Row where
  anchors := [.at 0x40392e]
  live := [⟨0x40393a,0x40398b,[]⟩,sys0 0x403954]

private def markerReturn : Row where
  anchors := [⟨0x4000d0,0x4000d0,[0x403954]⟩]
  live := [⟨0x403959,0x40396e,[]⟩,⟨0x405cea,0x405cec,[]⟩]

private theorem markerReturn_anchor {h} {s : KernelState}
    (anchor : ∃ p ∈ markerReturn.anchors, onSpan h (ThreadContext.capture s) p) :
    s.RIP = 0x4000d0 ∧ [0x403954] <+: callSites h := by
  obtain ⟨p,member,lo,hi,chain⟩ := anchor
  cases List.mem_singleton.mp member
  exact ⟨BitVec.toNat_inj.mp (Nat.le_antisymm hi lo),chain⟩

/-- Every read issued by the discard loop belongs to a collecting attempt with a one-byte marker. -/
theorem markerCollection_of_readPipes (source : ReachedSource) (returns : CallReturns) (phase : KillPhase)
    (post : PostForkSilent) (waitSite : WaitSite) (markerPipe : ReadPipeAt false) (outputPipe : ReadPipeAt true)
    {h w c} {e : Edge} (inv : Invariant installed h e.before w) (call : e.call = some c) (parent : c.tid = pid1)
    (nr : c.nr = 0) (caller : [0x403954] <+: callSites h) : MarkedCollection (fun m => m.size = 1) h := by
  obtain ⟨ctx,here,row⟩ := call_site (fun i => (source i).machine) inv call parent
  have table : ∀ x ∈ Coverage.syscallRows, x.2 = 0 → x.1 = 0x4000ce := by decide +kernel
  have ip := table _ row nr
  have holds : RowHolds markerReads := fun i => Row.holds_regs_src _ (by decide +kernel)
    (by simp [markerReads]) rfl (by simp [markerReads]) i (source i)
  apply markedCollection_at_pipeRead source returns post outputPipe holds rfl (by decide +kernel) (by decide +kernel) _ inv here _ (ip_of ip)
  · rintro pre t v i u es prior sel ⟨p,mem,lo,hi,_⟩ run
    cases List.mem_singleton.mp mem
    have anchor : t.RIP = 0x40392e := BitVec.toNat_inj.mp (Nat.le_antisymm hi lo)
    obtain ⟨st,m,c,mon,_,_,size,_,which⟩ := markerSplit_at_of_readPipe source returns phase post waitSite markerPipe prior sel (.inl anchor)
    obtain ⟨keys,j,r,t,q,coll,_,marked,_⟩ := mon
    rw [which.mp anchor] at size
    exact ⟨keys,j,r,t,q,m,coll.peer (by simp [Edge.call]),marked,size.symm⟩
  · exact ⟨sys0 0x403954,by simp [markerReads],by change 0x4000c0 ≤ ctx.RIP.toNat; omega,
      by change ctx.RIP.toNat ≤ 0x4000d0; omega,caller⟩

/-- The marker path seals the unstarted record on EOF. Its wait status, marker count,
and session base are still in their stack slots at the exit. -/
theorem markerExit_of_readPipes (source : ReachedSource) (returns : CallReturns) (phase : KillPhase)
    (post : PostForkSilent) (waitSite : WaitSite) (markerPipe : ReadPipeAt false) (outputPipe : ReadPipeAt true) :
    MarkerExit := by
  intro h s w inv sel ip
  have here := here_capture sel
  have pos : onSpan h (ThreadContext.capture s) ⟨0x405cea,0x405cec,[]⟩ :=
    ⟨by change 0x405cea ≤ s.RIP.toNat; rw [ip]; decide,by change s.RIP.toNat ≤ 0x405cec; rw [ip]; decide,List.nil_prefix⟩
  obtain ⟨st,words,base⟩ := markerDrainWords_of_readPipe source returns phase post waitSite markerPipe inv here
    ⟨⟨0x405cea,0x405cec,[]⟩,by simp [PathA],pos⟩
  have holds : RowHolds markerReturn := fun i => Row.holds_regs_src _ (by decide +kernel)
    (by simp [markerReturn]) rfl (by simp [markerReturn]) i (source i)
  obtain ⟨h0,s0,_,prior,sel0,anchor,zero,kept⟩ := eof_of_returnRow (fun i => (source i).machine) source holds rfl (by decide +kernel)
    (by decide +kernel) (fun a => ⟨(markerReturn_anchor a).1,.inl (markerReturn_anchor a).2⟩)
    inv sel ⟨⟨0x405cea,0x405cec,[]⟩,by simp [markerReturn],pos⟩ (by rw [ip]; decide)
  obtain ⟨ret,caller⟩ := markerReturn_anchor anchor
  obtain ⟨pre,e,idle,_,_,c,split,before,after,run,stack,call,pid,nr,res,quiet⟩ :=
    outputReturn_completion_stack source returns prior sel0 ret
  rw [zero] at res
  rw [stack] at caller
  obtain ⟨keys,j,r,t,q,m,coll,marked,size⟩ :=
    markerCollection_of_readPipes source returns phase post waitSite markerPipe outputPipe before call pid nr caller
  obtain ⟨status,f,_,wm,sealed⟩ :=
    sealedAtOutputEof_of_readPipe source post outputPipe before after run (.inl caller) call pid nr res coll marked
  have byte : 0 < m.size := by omega
  have «ends» : observedEnding status m[0]? = .notStarted := by
    simp [observedEnding,getElem?_pos m 0 byte]
  rw [«ends»,ReplyFrame.frameOf_notStarted] at sealed
  have wm0 := waiting_along idle (pre ++ [e]) wm (fun x mx c seen who => (quiet x mx c seen who).elim)
  exact ⟨keys,j,r,f,st,kept (by simpa [split] using wm0),sealed,words.count,words.status,base⟩

end ProvableZdr.Gate.Proof.Sub.SealSite.Plain
