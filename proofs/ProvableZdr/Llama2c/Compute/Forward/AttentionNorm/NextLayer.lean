import ProvableZdr.Llama2c.Compute.Forward.AttentionNorm.Reduce
import ProvableZdr.Llama2c.Compute.Forward.Layers.Normalize

namespace ProvableZdr.Llama2c.Compute.Forward.AttentionNorm
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open Scores (atBlock)
open RMSNorm.Root (π lookup)
private noncomputable abbrev img := Img.image

/-- The two new operands computed at the next-layer branch. All other live
    inputs have the register values they held when the preceding layer ended. -/
def layerArgs (v : Regs) (m : KernelData) : Regs :=
  (v.set 12 ⟨64,memLoad m (word v 7+48) 64⟩).set 10 ⟨64,word v 8 <<< 2⟩

structure NextInput (v : Regs) (m : KernelData) : Prop where
  save : Writable img.code m (word v 4+44) 4
  weights : Readable m (word v 7+48) 8
  weightsApart : Apart m (word v 7+48) 8 (word v 4+44) 4
  width : Readable m (word v 4+92) 4
  dim : memLoad m (word v 4+92) 32=4096
  dimApart : Apart m (word v 4+92) 4 (word v 4+44) 4
  bound : word v 9=4095
  x : Readable m (word v 14) 16384

/-- From a nonfinal layer's branch, initialize the next reduction, run the
    packed RMSnorm and quantize. All hypotheses refer to the branch registers
    and its explicit four-byte store, before any further machine execution. -/
theorem nextLayer {v m pos q s} (start : NextInput v m) (p : Input (layerArgs v m) (Layers.saveLayer v m))
    (u : QuantInput (layerArgs v m) (Layers.saveLayer v m) pos q s) (mx : MxcsrMasked v) :
    ∃ w n, StepsLe img 248410 (atBlock 152 (b152 π) v m) (atBlock 28 (b28 π) w n) ∧
      QueryReady (layerArgs v m) w (Layers.saveLayer v m) n pos ∧
      KeptBytes (Layers.saveLayer v m) n (preparedWrites (layerArgs v m) pos ++
        (setupWrites (word v 4) ++ (quantLayout (layerArgs v m) (Layers.saveLayer v m) q s).writes)) ∧
      KeptBytes m n ([(word v 4+44,4)] ++ (preparedWrites (layerArgs v m) pos ++
        (setupWrites (word v 4) ++ (quantLayout (layerArgs v m) (Layers.saveLayer v m) q s).writes))) := by
  obtain ⟨a,reduction,weight,offset,sp,x,divisor,out,bound,ctrl,_,frame,bp,r8,r11,r13,r15⟩ :=
    Layers.nextReductionLive lookup start.save start.weights start.weightsApart start.bound start.width start.dim start.dimApart start.x mx
  have row : word (layerArgs v m) 12=memLoad m (word v 7+48) 64 := by
    simp [word,layerArgs] <;> rfl
  have idx : word (layerArgs v m) 10=word v 8 <<< 2 := by unfold word layerArgs; rw [Vector.getElem_set_self]; rfl
  have rsp : word (layerArgs v m) 4=word v 4 := by simp [word,layerArgs]
  have reg : Held (layerArgs v m) a := by
    refine ⟨sp.trans rsp.symm,⟨?_,?_,weight.trans row.symm,?_,?_,?_,?_⟩,?_,?_,offset.trans idx.symm,?_,?_⟩
    · simpa [word,layerArgs] using out
    · simpa [word,layerArgs] using bp
    · simpa [word,layerArgs] using r13
    · simpa [word,layerArgs] using x
    · simpa [word,layerArgs] using r15
    · simpa [savedControls,layerArgs] using ctrl
    · simpa [word,layerArgs] using r8
    · simpa [word,layerArgs] using congrArg (BitVec.setWidth 32) (bound.trans start.bound.symm)
    · simpa [word,layerArgs] using congrArg (BitVec.setWidth 32) r11
    · simpa [scalar,layerArgs] using congrArg (fun z => (Value.get 128 z).setWidth 32) divisor
  obtain ⟨w,n,quant,ready,f⟩ := quantize (p.of_held reg) (u.of_held reg) (MxcsrMasked.of_saved ctrl mx)
  have df := Basic.Direction.steps Basic.Direction.frozen lookup (b:=152) (body:=b152 π) rfl reduction
  rw [reg.samePreparedWrites,reg.layout,sp] at f
  exact ⟨w,n,reduction.trans quant,ready.of_held reg (by simpa [layerArgs] using df),f,frame.trans f⟩

end ProvableZdr.Llama2c.Compute.Forward.AttentionNorm
