import ProvableZdr.Llama2c.Musl.Stdio.FdopenReturn
import ProvableZdr.Llama2c.Musl.Stdio.FdopenHeap
import ProvableZdr.Llama2c.Musl.Stdio.FileClearCall
import ProvableZdr.Llama2c.Musl.Stdio.WriteResumeFrame

namespace ProvableZdr.Llama2c.Musl.Stdio.Fdopen
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

abbrev fdWord (c : Call) := ((word c.args 7).setWidth 32).setWidth 64
abbrev childSlot (c : Call) := slot c (6 : Slot)
abbrev clearPC : Ptr := 0x40ebec

structure Registers (c : Call) (v : Regs) : Prop extends Remain c v where
  mode : word v 5=Fdopen.mode c
  fd : word v 12=fdWord c

theorem resumed {c a o H'} (caller : OpenEntry.Live c true a.call.args) (post : Mallocng.HeapPost a o H') :
    Registers c o.values := by
  have r := post.returns
  have align : a.call.rsp=childSlot c := caller.stack
  have rest := r.2.2
  refine ⟨⟨?_,rest.2.2.2.1.trans caller.r13,rest.2.2.2.2.1.trans caller.r14,rest.2.2.2.2.2.1.trans caller.r15,
    rest.2.2.2.2.2.2.trans caller.ctrl⟩,rest.2.1.trans caller.bp,rest.2.2.1.trans caller.r12⟩
  rw [r.2.1,align]; unfold childSlot slot; dsimp; bv_omega

theorem Registers.kept {c v w} (r : Registers c v) (saved : CalleeSavedKept v w) (sp : word w 4=slot c (5 : Slot)) :
    Registers c w :=
  ⟨⟨sp,saved.2.2.2.1.trans r.r13,saved.2.2.2.2.1.trans r.r14,saved.2.2.2.2.2.1.trans r.r15,
    saved.2.2.2.2.2.2.trans r.ctrl⟩,saved.2.1.trans r.mode,saved.2.2.1.trans r.fd⟩

structure ClearRoom (c : Call) (k : KernelData) (p : Ptr) : Prop where
  file : FileHeap.Storage k p
  read : Readable k (childSlot c) 8
  write : Writable code k (childSlot c) 8
  separate : Apart k (childSlot c) 8 p 232

/-- The positive malloc branch runs the real memset and resumes __fdopen with
the fd and mode still live. Every byte of the FILE header is now zero. -/
theorem cleared {c m p v} (h : ClearRoom c m p) (r : Registers c v) (ax : word v 0=p)
    (df : v[22].get 1=0) (s : List (Frame KernelData)) :
    ∃ w k, StepsLe image 50 (block 3 Fn.__fdopen.b3 v m s) (block 5 Fn.__fdopen.b5 w k s) ∧
      Registers c w ∧ word w 3=p ∧ w[22]=v[22] ∧ (∀ i<232, memLoad k (p+BitVec.ofNat 64 i) 8=0) ∧
      KeptBytes m k [(childSlot c,8),(p,232)] := by
  have branch : ∃ u, (block 3 Fn.__fdopen.b3 v m s).blockStep image=.next (block 4 Fn.__fdopen.b4 u m s) ∧
      Registers c u ∧ word u 0=p ∧ word u 3=p ∧ u[22]=v[22] := by
    rw [Thread.blockStep_enter lookup,Fn.__fdopen.b3_eval]
    unfold word at ax; rw [ax]
    simp only [BitVec.and_self,Refine.testFlags_ZF,beq_iff_eq,h.file.nonnull,↓reduceIte,Thread.transfer_jump_local,
      Thread.enter_of_func lookup,Fn.__fdopen.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    exact ⟨_,rfl,⟨⟨r.sp,r.r13,r.r14,r.r15,r.ctrl⟩,r.mode,r.fd⟩,ax,rfl,rfl⟩
  obtain ⟨u,go,live,ptr,bx,direction⟩ := branch
  let k := memStore m (childSlot c) clearPC
  have atLink : Value.get 64 u[4]-8=childSlot c := by change word u 4-8=_; rw [live.sp]; unfold childSlot slot; dsimp; bv_omega
  have call_ : ∃ args, (block 4 Fn.__fdopen.b4 u m s).blockStep image=.ofOption (Thread.enterFn image "memset" args k
      (.call "__fdopen" 5 (some ⟨64,clearPC⟩)::s)) ∧ word args 7=p ∧ word args 6=0 ∧ word args 2=232 ∧
      word args 4=childSlot c ∧ args[22]=u[22] ∧ CalleeSavedKept u args := by
    rw [Thread.blockStep_enter lookup,Fn.__fdopen.b4_eval,atLink,image_code,ite_eq_left h.write]
    exact ⟨_,rfl,ptr,rfl,rfl,rfl,rfl,CalleeSavedKept.refl _⟩
  obtain ⟨args,step,dst,byte,size,sp,dir,saved⟩ := call_
  let inner : Call := ⟨args,k⟩
  have frame := KeptBytes.store m (childSlot c) clearPC
  have top : inner.rsp=childSlot c := sp
  have pc : inner.ret=clearPC := by change memLoad k inner.rsp 64=_; rw [top]; exact memLoad_memStore_kernel code _ _ (by decide) (by decide) _ h.write
  have pre : FileClear.Entry inner := by
    refine ⟨?_,?_,?_,size,?_,⟨top ▸ frame.readable h.read,pc ▸ (by decide : clearPC.toNat<Memory.userLimit)⟩,?_⟩
    · change FileAccess k (word args 7); rw [dst]; exact WriteRequest.fileAccessOfSpace h.file.header frame.space
    · change (word args 7).toNat%16=0; rw [dst]; exact h.file.aligned
    · change (word args 6).setWidth 8=0; rw [byte]; rfl
    · change args[22].get 1=0; rw [dir,direction]; exact df
    · change Apart k inner.rsp 8 (word args 7) 232; rw [top,dst]; exact Apart.of_space' frame.space h.separate
  obtain ⟨o,post,resume⟩ := StepsLe.call FileClear.within (c:=inner) lookup step ⟨⟨rfl,rfl⟩,pre⟩
  have acc : Frame.accepts (some ⟨64,clearPC⟩) o.tag=true := by rw [post.1.1,pc]; decide
  have next : Thread.enter image "__fdopen" 5 o.values o.store s=some (block 5 Fn.__fdopen.b5 o.values o.store s) := by
    rw [Thread.enter_of_func lookup]; rfl
  have ksp : word o.values 4=slot c (5 : Slot) := by rw [post.1.2.1,top]; unfold childSlot slot; dsimp; bv_omega
  have kept := saved.trans post.1.2.2
  obtain ⟨content,bytes⟩ := FileClear.contents pre post
  have address : FileClear.dst inner=p := dst
  rw [address] at content
  change KeptBytes k o.store [(FileClear.dst inner,232)] at bytes
  rw [address] at bytes
  exact ⟨o.values,o.store,((StepsLe.blockAt lookup go (n:=3) (by decide)).trans (resume _ acc next)).mono (by change 3+(max 1 (Fn.__fdopen.counts 4).length + (42+1))≤50; decide),
    live.kept kept ksp,kept.1.trans bx,post.2.2.2.trans (dir.trans direction),content,frame.trans bytes⟩

end ProvableZdr.Llama2c.Musl.Stdio.Fdopen
