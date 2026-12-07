import ProvableZdr.Llama2c.MapWeights.Layout
import ProvableZdr.Llama2c.Img.Evals28
import ProvableZdr.Llama2c.Img.Evals29

namespace ProvableZdr.Llama2c.MapWeights.Classifier
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Compute.Forward Img.Fn.memory_map_weights
set_option maxRecDepth 15000
abbrev Out := Output Value KernelData Reg.count

def finishPair (v : Regs) (m : KernelData) :=
  memStore (memStore (memStore m (word v 0) (word v 14)) (word v 4+32) (word v 0))
    (word v 0+8) (word v 14+word v 13)

/-- The separately allocated classifier receives the last tensor's quant
    and scale pointers. Its descriptor is saved for the common epilogue. -/
theorem fill (v : Regs) (m : KernelData) (s : Frames) (q : Writable Img.image.code m (word v 0) 8)
    (save : Writable Img.image.code m (word v 4+32) 8) (scale : Writable Img.image.code m (word v 0+8) 8) :
    ∃ w, StepsLe Img.image 5 (block 34 (b34 π) v m s) (block 32 (b32 π) w (finishPair v m) s) ∧
      word w 14=word v 14+word v 13 ∧ RegistersKeptBut [14] v w := by
  have run : ∃ w, (block 34 (b34 π) v m s).blockStep Img.image=.next (block 32 (b32 π) w (finishPair v m) s) ∧
      word w 14=word v 14+word v 13 ∧ RegistersKeptBut [14] v w := by
    unfold word at q save scale
    unfold block; rw [Thread.blockStep_enter lookup,b34_eval]
    dsimp only
    simp only [writable_memStore_iff,q,save,scale,ite_true,Thread.transfer_jump_local,Thread.enter_of_func lookup]
    refine ⟨_,rfl,rfl,?_⟩
    program_kept_but
  obtain ⟨w,step,fields⟩ := run
  exact ⟨w,StepsLe.blockAt lookup step (by decide),fields⟩

def install (v : Regs) (m : KernelData) :=
  memStore m (word v 12+96) (memLoad m (word v 4+32) 64)

/-- The exact six pops and return word above the 104-byte local area and the reader return address. -/
structure Footer (c : Call) (v : Regs) (m : KernelData) : Prop where
  read : ∀ k∈[88,96,104,112,120,128,136], Readable m (word v 4+BitVec.ofNat 64 k) 8
  sp : word v 4+136=c.rsp
  pc : memLoad m (word v 4+136) 64=c.ret
  bounded : c.ret.toNat<Memory.userLimit
  bx : memLoad m (word v 4+88) 64=word c.args 3
  bp : memLoad m (word v 4+96) 64=word c.args 5
  r12 : memLoad m (word v 4+104) 64=word c.args 12
  r13 : memLoad m (word v 4+112) 64=word c.args 13
  r14 : memLoad m (word v 4+120) 64=word c.args 14
  r15 : memLoad m (word v 4+128) 64=word c.args 15
  controls : savedControls v=savedControls c.args

theorem epilogueBlock {c v m} (slotRead : Readable m (word v 4+32) 8)
    (slotWrite : Writable Img.image.code m (word v 12+96) 8) (f : Footer c v (install v m)) :
    ∃ o : Out, (block 32 (b32 π) v m []).blockStep Img.image = .done o ∧ c.Returns o ∧ o.store=install v m ∧ o.values[22]=v[22] := by
  have rd (k : Nat) (h : k∈[88,96,104,112,120,128,136]) :
      Readable (install v m) (Value.get 64 v[4]+BitVec.ofNat 64 k) 8 := f.read k h
  have bounded : (memLoad (install v m) (word v 4+136) 64).toNat<Memory.userLimit := f.pc ▸ f.bounded
  unfold block; rw [Thread.blockStep_enter lookup,b32_eval]
  dsimp only
  unfold word at slotRead slotWrite
  rw [ite_eq_left slotRead,ite_eq_left slotWrite]
  erw [ite_eq_left (rd 88 (by decide)),ite_eq_left (rd 96 (by decide)),ite_eq_left (rd 104 (by decide)),
    ite_eq_left (rd 112 (by decide)),ite_eq_left (rd 120 (by decide)),ite_eq_left (rd 128 (by decide)),
    ite_eq_left ⟨rd 136 (by decide),bounded⟩]
  simp only [Thread.transfer_returned,Thread.ret_nil]
  refine ⟨_,rfl,⟨congrArg (fun a : BitVec 64 => some (⟨64,a⟩ : Value)) f.pc,?_,
    f.bx,f.bp,f.r12,f.r13,f.r14,f.r15,f.controls⟩,rfl,rfl⟩
  change word v 4+144=c.rsp+8
  rw [←f.sp]; bv_omega

theorem epilogue {c v m} (slotRead : Readable m (word v 4+32) 8)
    (slotWrite : Writable Img.image.code m (word v 12+96) 8) (f : Footer c v (install v m)) :
    ∃ o : Out, ExecWithin Img.image 10 (block 32 (b32 π) v m []) o ∧ c.Returns o ∧ o.store=install v m ∧ o.values[22]=v[22] := by
  obtain ⟨o,step,abi,mem,df⟩ := epilogueBlock slotRead slotWrite f
  exact ⟨o,ExecWithin.doneAt lookup step (by decide),abi,mem,df⟩


end ProvableZdr.Llama2c.MapWeights.Classifier
