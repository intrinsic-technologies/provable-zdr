import ProvableZdr.Llama2c.Musl.Stdio.WriteVectors
import ProvableZdr.Llama2c.Musl.Stdio.KernelStep

namespace ProvableZdr.Llama2c.Musl.Stdio.WriteRequest
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

structure Request (c : Call) (fd : BitVec 32) (address n remain : Ptr) (v : Regs) : Prop extends Loop c address n remain v where
  number : callNumber v=20
  descriptor : (callArguments v).arg1=fd.signExtend 64
  iovec : (callArguments v).arg2=address
  length : (callArguments v).arg3=n
  allowed : Spec.Llama2c.ttyArgsOk 20 (callArguments v)=true

/-- The backedge and the initial call share this instruction sequence. The
descriptor is read from the FILE again on every retry. -/
theorem issue {c fd address n remain v m} (s : List (Frame KernelData)) (live : Loop c address n remain v)
    (read : Readable m (file c+120) 4) (descriptor : field m (file c) 120 32=fd)
    (allowed : fd=1 ∨ fd=2) (small : n.toNat≤2) :
    ∃ w regs, StepsLe image 4 (block 10 Fn.__stdio_write.b10 v m s) (block 11 Fn.__stdio_write.b11 w m s) ∧
      (block 11 Fn.__stdio_write.b11 w m s).blockStep image=.kernel regs m (.block "__stdio_write" 11 12 s) ∧
      Request c fd address n remain regs := by
  obtain ⟨sp,n32,n64,nr,iov,left,owner,ctrl⟩ := live
  have g : ∃ w, (block 10 Fn.__stdio_write.b10 v m s).blockStep image=.next (block 11 Fn.__stdio_write.b11 w m s) ∧
      word w 0=20 ∧ (callArguments w).arg1=fd.signExtend 64 ∧ (callArguments w).arg2=address ∧
      (callArguments w).arg3=n ∧ Loop c address n remain w := by
    rw [Thread.blockStep_enter lookup,Fn.__stdio_write.b10_eval]
    unfold word at owner
    simp only [owner,read,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.__stdio_write.ir,
      Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    exact ⟨_,rfl,nr,congrArg (BitVec.signExtend 64) descriptor,iov,n64,sp,n32,n64,nr,iov,left,owner,ctrl⟩
  obtain ⟨w,g,r,fdarg,vec,sz,reg.sp,reg.n32,reg.n64,reg.nr,reg.iov,reg.remaining,reg.owner,reg.controls⟩ := g
  have k : ∃ regs, (block 11 Fn.__stdio_write.b11 w m s).blockStep image=.kernel regs m (.block "__stdio_write" 11 12 s) ∧
      callNumber regs=20 ∧ (callArguments regs).arg1=fd.signExtend 64 ∧ (callArguments regs).arg2=address ∧
      (callArguments regs).arg3=n ∧ Loop c address n remain regs := by
    rw [Thread.blockStep_enter lookup,Fn.__stdio_write.b11_eval,Thread.transfer_call_sys]
    refine ⟨_,rfl,?_,fdarg,vec,sz,reg.sp,reg.n32,reg.n64,reg.nr,reg.iov,reg.remaining,reg.owner,reg.controls⟩
    change word w 0 &&& 0xffffffff=20; rw [r]; decide
  obtain ⟨regs,k,num,fdarg,vec,sz,live⟩ := k
  refine ⟨w,regs,StepsLe.blockAt lookup g (by decide : max 1 (Fn.__stdio_write.counts 10).length≤4),k,
    live,num,fdarg,vec,sz,?_⟩
  change (Spec.Llama2c.fdIn (callArguments regs).arg1 [1,2] && decide ((callArguments regs).arg3.toNat≤2))=true
  rw [sz,fdarg,decide_eq_true small]; rcases allowed with rfl|rfl <;> decide

/-- The public callback enters SYS_writev at 0x40f0d3 with the exact one
or two iovecs and the pending byte total for its return-value test. -/
theorem request (c : Call) {fd} (h : Input c fd) (s : List (Frame KernelData)) :
    ∃ t w regs, Thread.enterFn image "__stdio_write" c.args c.mem s=some t ∧
      StepsLe image 30 t (block 11 Fn.__stdio_write.b11 w (prepared c) s) ∧
      (block 11 Fn.__stdio_write.b11 w (prepared c) s).blockStep image=
        .kernel regs (prepared c) (.block "__stdio_write" 11 12 s) ∧
      Request c fd (iovAddr c) (iovCount c) (buffered c+count c) regs := by
  obtain ⟨t,v,entry,pre,reg⟩ := enter c h s
  obtain ⟨x,packed,rx⟩ := arrange h reg s
  obtain ⟨y,chosen,ry⟩ := choose rx (prepared c) s
  have rd := (frame c).readable (h.access.readAt 120 4 (by decide) (by decide))
  have desc := (h.fieldKept (spills c) 120 32 (by decide) (by decide)).trans h.descriptor
  obtain ⟨w,regs,site,sys,raw⟩ := issue s ry rd desc h.allowed (by unfold iovCount; split <;> decide)
  have packing := StepsLe.blockAt lookup packed (by decide : max 1 (Fn.__stdio_write.counts 1).length≤10)
  exact ⟨t,w,regs,entry,((pre.trans packing).trans chosen).trans site,sys,raw⟩

end ProvableZdr.Llama2c.Musl.Stdio.WriteRequest
