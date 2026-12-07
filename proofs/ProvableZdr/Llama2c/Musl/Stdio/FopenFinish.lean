import ProvableZdr.Llama2c.Musl.Stdio.FopenBranch

namespace ProvableZdr.Llama2c.Musl.Stdio.Fopen
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

abbrev childFrame : Frame KernelData := .call "fopen" 11 (some ⟨64,childPC⟩)

theorem Child.guard {c inner m token} (h : Child c inner m token)
    (w : Writable code m (slot c (6 : Slot)) 8) : inner.ret=childPC := by
  unfold Call.ret
  rw [h.mem,h.sp]; exact memLoad_memStore_kernel code _ _ (by decide) (by decide) _ w

theorem Child.resume {c inner m token o} (h : Child c inner m token) (ret : inner.Returns o)
    (w : Writable code m (slot c (6 : Slot)) 8) (s : List (Frame KernelData)) :
    Thread.ret image (childFrame::s) o=.next (block 11 Fn.fopen.b11 o.values o.store s) := by
  have pc := (congrArg (fun p : Ptr => some (⟨64,p⟩ : Value)) (h.guard w))
  unfold childFrame; rw [Thread.ret_call,ret.1,pc,ite_eq_left (by decide),Thread.enter_of_func lookup]; rfl

theorem Child.regs {c inner m token o} (h : Child c inner m token) (ret : inner.Returns o) :
    Remain c o.values ∧ word o.values 5=fd token := by
  refine ⟨⟨?_,ret.2.2.2.2.2.2.1.trans h.r14,ret.2.2.2.2.2.2.2.1.trans h.r15,
    ret.2.2.2.2.2.2.2.2.trans h.ctrl⟩,ret.2.2.2.1.trans h.bp⟩
  rw [ret.2.1,h.sp]; unfold slot; dsimp; bv_omega

theorem fileReturn {c v m} (r : Remain c v) (f : Footer c m) (ret : c.Returnable) (nz : word v 0≠0) :
    ∃ o, ExecWithin image 10 (block 11 Fn.fopen.b11 v m []) o ∧
      c.Returns o ∧ word o.values 0=word v 0 ∧ o.store=m := by
  have jump : ∃ w, (block 11 Fn.fopen.b11 v m []).blockStep image=.next (block 12 Fn.fopen.b12 w m []) ∧
      Remain c w ∧ word w 2=word v 0 := by
    rw [Thread.blockStep_enter lookup,Fn.fopen.b11_eval]; unfold word at nz
    simp only [BitVec.and_self,Refine.testFlags_ZF,beq_iff_eq,nz,↓reduceIte]
    exact ⟨_,rfl,⟨r.sp,r.r14,r.r15,r.ctrl⟩,rfl⟩
  obtain ⟨w,branch,r',dx⟩ := jump
  obtain ⟨o,path,abi,ax,store⟩ := finish f ret r'
  exact ⟨o,(StepsLe.blockAt lookup branch (n:=3) (by decide)).exec path,abi,ax.trans dx,store⟩

structure Cleanup (c : Call) (v : Regs) (token : Bool) : Prop extends Remain c v where
  number : callNumber v=3
  arg : (callArguments v).arg1=fd token
  zero : word v 2=0

theorem closeRequest {c v m token} (r : Remain c v) (bp : word v 5=fd token) (ax : word v 0=0)
    (s : List (Frame KernelData)) :
    ∃ w, StepsLe image 5 (block 11 Fn.fopen.b11 v m s) (block 17 Fn.fopen.b17 w m s) ∧ Cleanup c w token ∧ w[22]=v[22] := by
  have jump : ∃ w, (block 11 Fn.fopen.b11 v m s).blockStep image=.next (block 16 Fn.fopen.b16 w m s) ∧
      Remain c w ∧ word w 5=fd token ∧ word w 2=0 ∧ w[22]=v[22] := by
    rw [Thread.blockStep_enter lookup,Fn.fopen.b11_eval]; unfold word at ax; rw [ax]
    exact ⟨_,rfl,⟨r.sp,r.r14,r.r15,r.ctrl⟩,bp,rfl,rfl⟩
  obtain ⟨w,go,r',b,dx,df⟩ := jump
  have call_ : ∃ u, (block 16 Fn.fopen.b16 w m s).blockStep image=.next (block 17 Fn.fopen.b17 u m s) ∧
      Cleanup c u token ∧ u[22]=w[22] := by
    rw [Thread.blockStep_enter lookup,Fn.fopen.b16_eval]
    refine ⟨_,rfl,⟨⟨r'.sp,r'.r14,r'.r15,r'.ctrl⟩,by change (3 : BitVec 64) &&& 0xffffffff=3; decide,?_,dx⟩,rfl⟩
    change ((word w 5).setWidth 32).signExtend 64=fd token; rw [b]; cases token <;> rfl
  obtain ⟨u,sys,regs,df₂⟩ := call_
  exact ⟨u,(StepsLe.blockAt lookup go (n:=3) (by decide)).trans (StepsLe.blockAt lookup sys (n:=2) (by decide)),regs,df₂.trans df⟩

theorem closeReturn {c v m} (r : Remain c v) (dx : word v 2=0) (f : Footer c m) (ret : c.Returnable) :
    ∃ o, ExecWithin image 8 (block 18 Fn.fopen.b18 v m []) o ∧ c.Returns o ∧ word o.values 0=0 ∧ o.store=m := by
  have jump : ∃ w, (block 18 Fn.fopen.b18 v m []).blockStep image=.next (block 12 Fn.fopen.b12 w m []) ∧
      Remain c w ∧ word w 2=0 := by
    rw [Thread.blockStep_enter lookup,Fn.fopen.b18_eval]; exact ⟨_,rfl,⟨r.sp,r.r14,r.r15,r.ctrl⟩,dx⟩
  obtain ⟨w,go,r',zero⟩ := jump
  obtain ⟨o,done_,abi,ax,store⟩ := finish f ret r'
  exact ⟨o,(StepsLe.blockAt lookup go (n:=1) (by decide)).exec done_,abi,ax.trans zero,store⟩

end ProvableZdr.Llama2c.Musl.Stdio.Fopen
