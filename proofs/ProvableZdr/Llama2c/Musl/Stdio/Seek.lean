import ProvableZdr.Llama2c.Img.Evals428
import ProvableZdr.Llama2c.Img.Evals486
import ProvableZdr.Llama2c.Musl.Stdio.Inv
import LinuxUserProofs.VM.PendingCall
import ProvableZdr.Llama2c.Musl.Fn.Tail
import ProvableZdr.Llama2c.Musl.Stdio.RegistryBounds

namespace ProvableZdr.Llama2c
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img


namespace Musl.Stdio.Seek

set_option maxRecDepth 8192 in
private theorem lookup___stdio_seek : image.func "__stdio_seek" = some (Fn.__stdio_seek.ir place___stdio_seek) :=
  Image.ofList_func (code := code) namesNodup (e := ⟨Fn.__stdio_seek.fn, place___stdio_seek⟩)
    (i := entries.findIdx (fun e => e.fn.name == "__stdio_seek")) rfl

set_option maxRecDepth 8192 in
theorem lookup___lseek : image.func "__lseek" = some (Fn.__lseek.ir place___lseek) :=
  Image.ofList_func (code := code) namesNodup (e := ⟨Fn.__lseek.fn, place___lseek⟩)
    (i := entries.findIdx (fun e => e.fn.name == "__lseek")) rfl

private noncomputable abbrev caller (v : Regs) (k : KernelData) (s : List (Frame KernelData)) :
    Thread KernelData := ⟨"__stdio_seek", 0, 0, ⟨v, Fn.__stdio_seek.b0 place___stdio_seek, k⟩, s⟩

noncomputable abbrev callee (b : Nat) (body : Placement → Body KernelData)
    (v : Regs) (k : KernelData) (s : List (Frame KernelData)) : Thread KernelData :=
  ⟨"__lseek", b, 0, ⟨v, body place___lseek, k⟩, s⟩

/-- Execute the linked callback up to the syscall, retaining the signed fd,
the original offset and the sign-extended whence in the captured registers. -/
theorem requestRaw (v : Regs) (k : KernelData) (s : List (Frame KernelData))
    (read : Readable k (word v 7 + 120) 4) :
    ∃ t x args, Thread.enterFn image "__stdio_seek" v k s = some t ∧
      StepsLe image 5 t (callee 1 Fn.__lseek.b1 x k s) ∧
      (callee 1 Fn.__lseek.b1 x k s).blockStep image = .kernel args k (.block "__lseek" 1 2 s) ∧
      callNumber args = 8 ∧ (callArguments args).arg1 = (memLoad k (word v 7 + 120) 32).signExtend 64 ∧
      (callArguments args).arg2 = word v 6 ∧ (callArguments args).arg3 = ((word v 2).setWidth 32).signExtend 64 ∧
      Keep v args ∧ args[22]=v[22] := by
  have entry : Thread.enterFn image "__stdio_seek" v k s = some (caller v k s) := by
    rw [Thread.enterFn_of_func lookup___stdio_seek]; rfl
  unfold word at read
  have jump : ∃ w, (caller v k s).blockStep image = .next (callee 0 Fn.__lseek.b0 w k s) ∧
      word w 7 = (memLoad k (word v 7 + 120) 32).setWidth 64 ∧ word w 6 = word v 6 ∧ (word w 2).setWidth 32 = (Value.get 64 v[2]).setWidth 32 ∧ Keep v w ∧ w[22]=v[22] := by
    refine ⟨?_, ?step, ?_⟩
    case step =>
      rw [Thread.blockStep_enter lookup___stdio_seek, Fn.__stdio_seek.b0_eval]
      simp only [read, ↓reduceIte, Thread.transfer_jump_fn, Thread.enterFn_of_func lookup___lseek]
      rfl
    exact ⟨rfl,rfl,rfl,Keep.refl _,rfl⟩
  obtain ⟨w,jump,wf,wo,ww,kw,dw⟩ := jump
  have prep : ∃ x, (callee 0 Fn.__lseek.b0 w k s).blockStep image =
      .next (callee 1 Fn.__lseek.b1 x k s) ∧ word x 0 = 8 ∧ word x 7 = ((word w 7).setWidth 32).signExtend 64 ∧ word x 6 = word v 6 ∧
      word x 2 = ((word w 2).setWidth 32).signExtend 64 ∧ Keep w x ∧ x[22]=w[22] := by
    refine ⟨?_, ?step, ?_⟩
    case step =>
      rw [Thread.blockStep_enter lookup___lseek, Fn.__lseek.b0_eval]
      simp only [Thread.transfer_jump_local, Thread.enter_of_func lookup___lseek, Fn.__lseek.ir,
        Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
      rfl
    exact ⟨rfl,rfl,wo,rfl,Keep.refl _,rfl⟩
  obtain ⟨x,prep,nr,f,offset,mword,kx,dx⟩ := prep
  have steps₁ := StepsLe.blockAt lookup___stdio_seek jump (by decide : max 1 (Fn.__stdio_seek.counts 0).length ≤ 2)
  have steps₂ := StepsLe.blockAt lookup___lseek prep (by decide : max 1 (Fn.__lseek.counts 0).length ≤ 3)
  refine ⟨_, _, ?_, entry, steps₁.trans steps₂, ?sys, ?releaseRule⟩
  case sys =>
    rw [Thread.blockStep_enter lookup___lseek, Fn.__lseek.b1_eval, Thread.transfer_call_sys]
  case releaseRule =>
    have num : word x 0 &&& 0xffffffff = 8 := by rw [nr]; decide
    have signedFd : word x 7 = (memLoad k (word v 7 + 120) 32).signExtend 64 := by
      simpa [wf] using f
    exact ⟨num,signedFd,offset,mword.trans (congrArg (BitVec.signExtend 64) ww),
      (kw.trans kx).trans (Keep.refl _),dx.trans dw⟩

/-- The checkpoint uses fd 3 with a zero displacement. -/
theorem requestAtDF (v : Regs) (k : KernelData) (s : List (Frame KernelData))
    (read : Readable k (word v 7 + 120) 4) (fd : memLoad k (word v 7 + 120) 32 = 3)
    (off : word v 6 = 0) (whence : (word v 2).setWidth 32 = 1 ∨ (word v 2).setWidth 32 = 2) :
    ∃ t x args, Thread.enterFn image "__stdio_seek" v k s = some t ∧
      StepsLe image 5 t (callee 1 Fn.__lseek.b1 x k s) ∧
      (callee 1 Fn.__lseek.b1 x k s).blockStep image = .kernel args k (.block "__lseek" 1 2 s) ∧
      callNumber args = 8 ∧ (callArguments args).arg1 = 3 ∧ (callArguments args).arg2 = 0 ∧
      (callArguments args).arg3 = ((word v 2).setWidth 32).signExtend 64 ∧
      ((callArguments args).arg3 = 1 ∨ (callArguments args).arg3 = 2) ∧ Keep v args ∧ args[22]=v[22] := by
  obtain ⟨t,x,args,ent,steps,sys,nr,first,offset,mode,keep,df⟩ := requestRaw v k s read
  refine ⟨t,x,args,ent,steps,sys,nr,?_,offset.trans off,mode,?_,keep,df⟩
  · rw [first,fd]; rfl
  · rcases whence with h | h <;> rw [mode,h] <;> decide

theorem requestAt (v : Regs) (k : KernelData) (s : List (Frame KernelData))
    (read : Readable k (word v 7 + 120) 4) (fd : memLoad k (word v 7 + 120) 32 = 3)
    (off : word v 6 = 0) (whence : (word v 2).setWidth 32 = 1 ∨ (word v 2).setWidth 32 = 2) :
    ∃ t x args, Thread.enterFn image "__stdio_seek" v k s = some t ∧
      StepsLe image 5 t (callee 1 Fn.__lseek.b1 x k s) ∧
      (callee 1 Fn.__lseek.b1 x k s).blockStep image = .kernel args k (.block "__lseek" 1 2 s) ∧
      callNumber args = 8 ∧ (callArguments args).arg1 = 3 ∧ (callArguments args).arg2 = 0 ∧
      (callArguments args).arg3 = ((word v 2).setWidth 32).signExtend 64 ∧
      ((callArguments args).arg3 = 1 ∨ (callArguments args).arg3 = 2) ∧ Keep v args := by
  obtain ⟨t,x,args,enter,steps,sys,nr,one,two,three,mode,keep,_⟩ := requestAtDF v k s read fd off whence
  exact ⟨t,x,args,enter,steps,sys,nr,one,two,three,mode,keep⟩

theorem request_kept (v : Regs) (k : KernelData) (s : List (Frame KernelData))
    (read : Readable k (word v 7 + 120) 4) (fd : memLoad k (word v 7 + 120) 32 = 3)
    (off : word v 6 = 0) (whence : (word v 2).setWidth 32 = 1 ∨ (word v 2).setWidth 32 = 2) :
    ∃ t u args, Thread.enterFn image "__stdio_seek" v k s = some t ∧ StepsLe image 5 t u ∧
      u.blockStep image = .kernel args k (.block "__lseek" 1 2 s) ∧
      callNumber args = 8 ∧ Spec.Llama2c.ttyArgsOk (callNumber args).toNat (callArguments args) = true ∧ Keep v args := by
  obtain ⟨t,x,args,enter,path,sys,num,fd,offset,_,mode,kept⟩ := requestAt v k s read fd off whence
  refine ⟨t,_,args,enter,path,sys,num,?_,kept⟩
  rw [num]
  change ((callArguments args).arg1 == 3 && (callArguments args).arg2 == 0 &&
    ((callArguments args).arg3 == 1 || (callArguments args).arg3 == 2)) = true
  rcases mode with h|h <;> rw [fd,offset,h] <;> decide

theorem request (v : Regs) (k : KernelData) (s : List (Frame KernelData))
    (read : Readable k (word v 7 + 120) 4) (fd : memLoad k (word v 7 + 120) 32 = 3)
    (off : word v 6 = 0) (whence : (word v 2).setWidth 32 = 1 ∨ (word v 2).setWidth 32 = 2) :
    ∃ t u args, Thread.enterFn image "__stdio_seek" v k s = some t ∧ StepsLe image 5 t u ∧
      u.blockStep image = .kernel args k (.block "__lseek" 1 2 s) ∧
      callNumber args = 8 ∧ Spec.Llama2c.ttyArgsOk (callNumber args).toNat (callArguments args) = true := by
  obtain ⟨t,u,args,enter,steps,sys,nr,rule,_⟩ := request_kept v k s read fd off whence
  exact ⟨t,u,args,enter,steps,sys,nr,rule⟩

theorem checkpoint_kept (v : Regs) (k : KernelData) (s : List (Frame KernelData))
    (file : FileRep k (word v 7) .checkpoint) (off : word v 6 = 0)
    (whence : (word v 2).setWidth 32 = 1 ∨ (word v 2).setWidth 32 = 2) :
    ∃ t u args, Thread.enterFn image "__stdio_seek" v k s = some t ∧ StepsLe image 5 t u ∧
      u.blockStep image = .kernel args k (.block "__lseek" 1 2 s) ∧
      callNumber args = 8 ∧ Spec.Llama2c.ttyArgsOk (callNumber args).toNat (callArguments args) = true ∧ Keep v args := by
  apply request_kept v k s _ file.descriptor off whence
  have atOff : (word v 7 + 120).toNat = (word v 7).toNat + 120 :=
    toNat_add_ofNat file.readable.1 (by decide : 120 < fileBytes)
  apply file.readable.sub <;> simp only [fileBytes, atOff] <;> omega

theorem checkpoint (v : Regs) (k : KernelData) (s : List (Frame KernelData))
    (file : FileRep k (word v 7) .checkpoint) (off : word v 6 = 0)
    (whence : (word v 2).setWidth 32 = 1 ∨ (word v 2).setWidth 32 = 2) :
    ∃ t u args, Thread.enterFn image "__stdio_seek" v k s = some t ∧ StepsLe image 5 t u ∧
      u.blockStep image = .kernel args k (.block "__lseek" 1 2 s) ∧
      callNumber args = 8 ∧ Spec.Llama2c.ttyArgsOk (callNumber args).toNat (callArguments args) = true := by
  obtain ⟨t,u,args,enter,steps,sys,nr,rule,_⟩ := checkpoint_kept v k s file off whence
  exact ⟨t,u,args,enter,steps,sys,nr,rule⟩

/-- The syscall's reply block tail-calls the registry normalizer. This covers
every raw result, including the failure path that stores an errno in TLS. -/
theorem reply (c : Call) (ret : c.Returnable)
    (errorReady : Musl.ErrorResult (word c.args 0) → Musl.SyscallRetErrorOk image.code (c.args,c.mem)) :
    ∃ o, ExecWithin image 16 (callee 2 Fn.__lseek.b2 c.args c.mem []) o ∧ c.Returns o ∧
      word o.values 0 = (if Musl.ErrorResult (word c.args 0) then -1 else word c.args 0) ∧
      KeptBytes c.mem o.store (errnoWrites c) ∧
      (Musl.ErrorResult (word c.args 0) → memLoad o.store (Musl.errnoSlot c.mem (word c.args 53)) 32 =
        (-(word c.args 0)).setWidth 32) ∧ (¬Musl.ErrorResult (word c.args 0) → o.store = c.mem) := by
  have transfer : ∃ u, (callee 2 Fn.__lseek.b2 c.args c.mem []).blockStep image =
      .ofOption (Thread.enterFn image "__syscall_ret" u c.mem []) ∧ Keep c.args u ∧
      word u 7 = word c.args 0 ∧ word u 53 = word c.args 53 := by
    rw [Thread.blockStep_enter lookup___lseek,Fn.__lseek.b2_eval,Thread.transfer_jump_fn]
    exact ⟨_,rfl,Keep.refl _,rfl,rfl⟩
  obtain ⟨u,jump,kept,raw,fs⟩ := transfer
  let inner : Call := ⟨u,c.mem⟩
  have sp : word u 4 = c.rsp := congrArg (Value.get 64) kept.2.1
  have innerRet := kept.tail_returnable ret
  have pre : (Musl.syscallRetSpec image.code).pre (u,c.mem) u c.mem := by
    refine ⟨rfl,rfl,innerRet.1,innerRet.2,?_⟩
    intro h
    exact errno_ready_of_slots (errorReady (raw ▸ h)) sp fs
  obtain ⟨t,o,entry,ex,post⟩ := syscallRet_within _ u c.mem pre
  rw [entry] at jump
  obtain ⟨returns,value,frame,err,ok⟩ := syscallRet_post inner post
  have ranges : errnoWrites inner = errnoWrites c := by
    unfold errnoWrites; change [(word u 4-16,8),(word u 4-32,8),(Musl.errnoSlot c.mem (word u 53),4)] = _
    rw [sp,fs]
  refine ⟨o,(StepsLe.blockAt lookup___lseek jump (by decide : max 1 (Fn.__lseek.counts 2).length ≤ 2)).exec ex,
    kept.tail_returns returns,?_,ranges ▸ frame,?_,?_⟩
  · rw [value]; change (if Musl.ErrorResult (word u 7) then -1 else word u 7) = _; rw [raw]
  · intro bad; rw [←fs,←raw]; exact err (raw ▸ bad)
  · intro good; exact ok (raw ▸ good)

end Musl.Stdio.Seek
end ProvableZdr.Llama2c
