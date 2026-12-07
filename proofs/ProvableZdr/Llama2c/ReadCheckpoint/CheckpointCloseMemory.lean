import ProvableZdr.Llama2c.Calls.FcloseHeap
import ProvableZdr.Llama2c.Musl.Stdio.FcloseTimer

namespace ProvableZdr.Llama2c.ReadCheckpoint.TimerReader
open X86 X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Musl.Stdio Llama2c.Calls

/-- If an expiry occurs after a user store, the same timer was armed before it.
    Move the whole history to the pre-store kernel, preserving the actual final store. -/
private theorem beforeStore {a b : KernelData} (time : TimersExpired a b) (p v : Ptr)
    {k : KernelData} (eqn : a = memStore k p v) :
    ∃ m, TimersExpired k m ∧ b = memStore m p v := by
  induction time generalizing k with
  | refl =>
    exact ⟨k,.refl _,eqn⟩
  | @expire a b file opened st dl tm found kind armed tail ih =>
    subst a
    obtain ⟨_,stored⟩ := (KeptBytes.store k p v).eq
    have actual : k.openFiles.openFiles.get? file = some opened := by rw [stored] at found; exact found
    obtain ⟨m,h,atEnd⟩ := ih (k:=expiredKernel k file st dl tm) (memStore_expiredKernel ..).symm
    exact ⟨m,.expire tm actual kind armed h,atEnd⟩

private theorem timerSame {k m} (time : TimersExpired k m) :
    SameMem k m ∧ (Musl.CallsReady k → Musl.CallsReady m) ∧ m.currentProcess? = k.currentProcess? := by
  refine ⟨⟨time.memory.1,time.memory.2.1,(expiredFileFrame time).1⟩,Musl.CallsReady.expiryKeeps.along time,?_⟩
  induction time with
  | refl => rfl
  | expire _ _ _ _ _ ih => exact ih

/-- The kernel immediately before the callback's final stack write. Both timer histories
    are included, so the equality is with the output used by the actual fclose. -/
theorem closeSame {cb : Call} {fd inode out rs} (post : Close.timerSpec.post ⟨cb,fd,inode⟩ out rs)
    (ready : Musl.CallsReady (Close.saved cb)) :
    ∃ m, SameMem (Close.saved cb) m ∧ Musl.CallsReady m ∧ m.currentProcess? = (Close.saved cb).currentProcess? ∧
      out.store = Close.replyStore cb m := by
  obtain ⟨start,nominal,before,core,after_,_⟩ := post
  obtain ⟨_,_,source,_,tid,args,k,dst,_,cur,phase,_,_,_,effect,back,_,_,fs,space,backing,store,_,_⟩ := core
  have before' := timerSame before
  have enter := phaseSame phase (phase.current.symm.trans cur)
  obtain ⟨kernel,proc,current⟩ := closeKept effect (enter.2.1 (before'.2.1 ready))
  have leave := phaseSame back (current.trans cur)
  obtain ⟨m,h,actual⟩ := beforeStore after_ (cb.rsp-16) 0x40ef27 store
  have final := timerSame h
  exact ⟨m,((before'.1.trans enter.1).trans ⟨space,backing,fs⟩).trans final.1,
    final.2.1 (leave.2.1 kernel),final.2.2.trans (leave.2.2.trans (proc.trans (enter.2.2.trans before'.2.2))),actual⟩

theorem closeAgree {c : Call} {kind below above fd inode mid rs} (h : FcloseFrame c kind below above)
    {f cb : Call} (flush : Fclose.Child c f (Fclose.pushed c) Fclose.flushPC)
    (close : Fclose.Child c cb (Fflush.emptyStore f) Fclose.closePC)
    (post : Close.timerSpec.post ⟨cb,fd,inode⟩ mid rs) (ready : Musl.CallsReady (Close.saved cb)) :
    Agree cb.mem mid.store c.rsp below above := by
  obtain ⟨k,same,_,_,store⟩ := closeSame post ready
  have first := Close.spillFrame cb
  have last : KeptBytes k mid.store [(cb.rsp-16,8)] := store ▸ KeptBytes.store k _ _
  have win := h.closeWindow flush close
  have view := same.mspace.trans first.space
  refine ⟨last.space.trans view,?_⟩
  intro p bits outside
  have sp : cb.rsp-16 = c.rsp-BitVec.ofNat 64 48 := by rw [close.sp]; exact FcloseFrame.childSlot16 c
  have off : Apart cb.mem p (bits/8) (cb.rsp-16) 8 := by
    rw [sp]; exact win.outApart outside (inWindowAt 48 (by have := h.deep; omega) h.top)
  exact (last.load outside.1 (fun r hr => List.mem_singleton.mp hr ▸ Apart.of_space' view off)).trans
    ((same.load _ _).trans (first.load outside.1 (fun r hr => List.mem_singleton.mp hr ▸ off)))

end ProvableZdr.Llama2c.ReadCheckpoint.TimerReader
