import ProvableZdr.Llama2c.Musl.Stdio.OpenKernel
import ProvableZdr.Llama2c.Musl.Stdio.RegistryBounds
import ProvableZdr.Llama2c.Musl.Stdio.Direction
import ProvableZdr.Llama2c.Img.Evals235

namespace ProvableZdr.Llama2c.Musl.Stdio.Fopen
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

noncomputable abbrev block := OpenEntry.fopenBlock
theorem lookup : image.func "fopen"=some (Fn.fopen.ir place_fopen) := OpenEntry.lookup false
abbrev normPC : Ptr := 0x40880e
abbrev spilled (v : Regs) (m : KernelData) := memStore m (word v 4-8) normPC
noncomputable abbrev normRanges (v : Regs) (m : KernelData) : List Range :=
  [(word v 4-8,8),(word v 4-8-16,8),(word v 4-8-32,8),(Musl.errnoSlot (spilled v m) (word v 53),4)]

structure NormRoom (v : Regs) (m : KernelData) : Prop where
  read : Readable m (word v 4-8) 8
  write : Writable code m (word v 4-8) 8
  errno : Musl.ErrorResult (word v 0) → ∀ u : Regs, word u 4=word v 4-8 → word u 53=word v 53 →
    Musl.SyscallRetErrorOk image.code (u,spilled v m)

structure Normal (v : Regs) (m : KernelData) (w : Regs) (k : KernelData) : Prop where
  saved : CalleeSavedKept v w
  sp : word w 4=word v 4
  ax : word w 0=if Musl.ErrorResult (word v 0) then -1 else word v 0
  frame : KeptBytes m k (normRanges v m)
  errno : Musl.ErrorResult (word v 0) → memLoad k (Musl.errnoSlot (spilled v m) (word v 53)) 32=(-(word v 0)).setWidth 32
  success : ¬ Musl.ErrorResult (word v 0) → k=spilled v m

theorem normalize {v m} (h : NormRoom v m) (s : List (Frame KernelData)) :
    ∃ w k, StepsLe image 17 (block 5 Fn.fopen.b5 v m s) (block 6 Fn.fopen.b6 w k s) ∧ Normal v m w k := by
  have jump : ∃ u, (block 5 Fn.fopen.b5 v m s).blockStep image=.ofOption
      (Thread.enterFn image "__syscall_ret" u (spilled v m) (.call "fopen" 6 (some ⟨64,normPC⟩)::s)) ∧
      word u 7=word v 0 ∧ word u 4=word v 4-8 ∧ word u 53=word v 53 ∧ CalleeSavedKept v u := by
    rw [Thread.blockStep_enter lookup,Fn.fopen.b5_eval]; dsimp only
    erw [ite_eq_left h.write]; exact ⟨_,rfl,rfl,rfl,rfl,CalleeSavedKept.refl _⟩
  obtain ⟨u,jump,raw,sp,fs,saved⟩ := jump
  let child : Call := ⟨u,spilled v m⟩
  have fr := KeptBytes.store m (word v 4-8) normPC
  have pc : child.ret=normPC := by
    change memLoad (spilled v m) (word u 4) 64=_; rw [sp]; exact memLoad_memStore_kernel code _ _ (by decide) (by decide) _ h.write
  have pre : (Musl.syscallRetSpec image.code).pre (u,spilled v m) u (spilled v m) := by
    refine ⟨rfl,rfl,?_,?_,fun err => h.errno (raw ▸ err) u sp fs⟩
    · change Readable _ (word u 4) 8; rw [sp]; exact fr.readable h.read
    · change child.ret.toNat<_; rw [pc]; decide
  obtain ⟨o,post,resume⟩ := StepsLe.call syscallRet_within lookup jump pre
  obtain ⟨ret,val,kept,err,ok⟩ := syscallRet_post child post
  have accept : Frame.accepts (some ⟨64,normPC⟩) o.tag=true := by rw [ret.1,pc]; rfl
  have here : Thread.enter image "fopen" 6 o.values o.store s=some (block 6 Fn.fopen.b6 o.values o.store s) := by
    rw [Thread.enter_of_func lookup]; rfl
  have same : word o.values 4=word v 4 := by rw [ret.2.1]; change word u 4+8=_; rw [sp]; bv_omega
  have ranges : [(word v 4-8,8)]++errnoWrites child=normRanges v m := by
    change _++[(word u 4-16,8),(word u 4-32,8),(Musl.errnoSlot _ (word u 53),4)]=_; rw [sp,fs]; rfl
  refine ⟨_,_,(resume _ accept here).mono (by decide : max 1 (Fn.fopen.counts 5).length+15≤17),⟨saved.trans ret.2.2,same,?_,ranges ▸ fr.trans kept,?_,fun e => ok (raw ▸ e)⟩⟩
  · rw [val]; change (if Musl.ErrorResult (word u 7) then -1 else word u 7)=_; rw [raw]
  · intro e; rw [←fs,←raw]; exact err (raw ▸ e)

end ProvableZdr.Llama2c.Musl.Stdio.Fopen
