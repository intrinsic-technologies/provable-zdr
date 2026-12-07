import ProvableZdr.Llama2c.Musl.Stdio.WriteRequest
import ProvableZdr.Llama2c.Musl.Stdio.RegistryBounds

namespace ProvableZdr.Llama2c.Musl.Stdio.WriteRequest
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

def link : Ptr := 0x40f0dd
def spilled (v : Regs) (m : KernelData) := memStore m (word v 4-8) link
noncomputable def normalRanges (v : Regs) (m : KernelData) : List Range :=
  [(word v 4-8,8),(word v 4-8-16,8),(word v 4-8-32,8),(Musl.errnoSlot (spilled v m) (word v 53),4)]

structure NormalReady (v : Regs) (m : KernelData) : Prop where
  read : Readable m (word v 4-8) 8
  write : Writable code m (word v 4-8) 8
  errno : Musl.ErrorResult (word v 0) → ∀ u : Regs, word u 4=word v 4-8 → word u 53=word v 53 →
    Musl.SyscallRetErrorOk image.code (u,spilled v m)

theorem Loop.kept {c p n remain v w} (h : Loop c p n remain v) (k : CalleeSavedKept v w)
    (sp : word w 4=word v 4) : Loop c p n remain w :=
  ⟨sp.trans h.sp,k.1.trans h.n32,k.2.1.trans h.n64,k.2.2.1.trans h.nr,k.2.2.2.1.trans h.iov,
    k.2.2.2.2.1.trans h.remaining,k.2.2.2.2.2.1.trans h.owner,k.2.2.2.2.2.2.trans h.controls⟩

/-- On return from writev the callback calls the real errno normalizer at
0x405fe9. Its return address and scratch frame are included in the effect. -/
theorem normalize {c address n remain v m} (s : List (Frame KernelData)) (live : Loop c address n remain v)
    (ready : NormalReady v m) :
    ∃ w out, StepsLe image 17 (block 12 Fn.__stdio_write.b12 v m s) (block 13 Fn.__stdio_write.b13 w out s) ∧
      Loop c address n remain w ∧ word w 0=(if Musl.ErrorResult (word v 0) then -1 else word v 0) ∧
      KeptBytes m out (normalRanges v m) ∧
      (Musl.ErrorResult (word v 0) → memLoad out (Musl.errnoSlot (spilled v m) (word v 53)) 32=(-(word v 0)).setWidth 32) ∧
      (¬Musl.ErrorResult (word v 0) → out=spilled v m) := by
  have jump : ∃ u, (block 12 Fn.__stdio_write.b12 v m s).blockStep image=.ofOption
      (Thread.enterFn image "__syscall_ret" u (spilled v m) (.call "__stdio_write" 13 (some ⟨64,link⟩)::s)) ∧
      word u 7=word v 0 ∧ word u 4=word v 4-8 ∧ word u 53=word v 53 ∧ CalleeSavedKept v u := by
    rw [Thread.blockStep_enter lookup,Fn.__stdio_write.b12_eval]; dsimp only
    erw [ite_eq_left ready.write]; exact ⟨_,rfl,rfl,rfl,rfl,CalleeSavedKept.refl _⟩
  obtain ⟨u,jump,raw,sp,fs,k⟩ := jump
  let child : Call := ⟨u,spilled v m⟩
  have first := KeptBytes.store m (word v 4-8) link
  have tag : child.ret=link := by
    change memLoad (spilled v m) (word u 4) 64=_
    rw [sp]; exact memLoad_memStore_kernel code m _ (by decide) (by decide) _ ready.write
  have pre : (Musl.syscallRetSpec image.code).pre (u,spilled v m) u (spilled v m) := by
    refine ⟨rfl,rfl,?_,?_,fun h => ready.errno (raw ▸ h) u sp fs⟩
    · change Readable _ (word u 4) 8; rw [sp]; exact first.readable ready.read
    · change child.ret.toNat<_; rw [tag]; decide
  obtain ⟨o,post,resume⟩ := StepsLe.call syscallRet_within lookup jump pre
  obtain ⟨ret,value,kept,err,ok⟩ := syscallRet_post child post
  have accept : Frame.accepts (some ⟨64,link⟩) o.tag=true := by rw [ret.1,tag]; rfl
  have back : Thread.enter image "__stdio_write" 13 o.values o.store s=some (block 13 Fn.__stdio_write.b13 o.values o.store s) := by
    rw [Thread.enter_of_func lookup]; rfl
  have same : word o.values 4=word v 4 := by rw [ret.2.1]; change word u 4+8=_; rw [sp]; bv_omega
  have footprint : [(word v 4-8,8)]++errnoWrites child=normalRanges v m := by
    change _++[(word u 4-16,8),(word u 4-32,8),(Musl.errnoSlot _ (word u 53),4)]=_; rw [sp,fs]; rfl
  refine ⟨_,_,(resume _ accept back).mono (by decide : max 1 (Fn.__stdio_write.counts 12).length+15≤17),
    live.kept (k.trans ret.2.2) same,?_,footprint ▸ first.trans kept,?_,fun h => ok (raw ▸ h)⟩
  · rw [value]; change (if Musl.ErrorResult (word u 7) then -1 else word u 7)=_; rw [raw]
  · intro h; rw [←fs,←raw]; exact err (raw ▸ h)

end ProvableZdr.Llama2c.Musl.Stdio.WriteRequest
