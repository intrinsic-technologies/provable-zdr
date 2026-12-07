import ProvableZdr.Llama2c.Compute.Forward.Quantization.Classifier

namespace ProvableZdr.Llama2c.Compute.Forward.Quantization
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Projection (Outside)

structure Protected (v : Regs) (m : KernelData) (file q scale : BitVec 64) (W : List Range) : Prop where
  fields : Outside (word v 4+56,64) W
  saved : Outside (word v 4+312,56) W
  transformer : Outside (Projection.Classifier.transformer v m,248) W
  input : Outside (Site.classifier.descriptor v m,16) W
  weight : Outside ((classifierMatrix v m file q scale).weightDesc,16) W
  group : Outside (Quantize.groupSize Img.place_quantize,4) W

/-- Carry the classifier preconditions through the in-place normalization of
    x. Its new float values are the input of quantize. -/
theorem ClassifierSpace.after {v w m k c file q scale W} (s : ClassifierSpace v m c file q scale)
    (frame : KeptBytes m k W) (p : Protected v m file q scale W)
    (sp : word w 4 = word v 4) (x : word w 14 = word v 14) :
    ClassifierSpace w k c file q scale ∧ classifierMatrix w k file q scale = classifierMatrix v m file q scale ∧
      classifierWrites w k q scale = classifierWrites v m q scale := by
  have read : Readable m (word v 4+56) 64 := (⟨by decide,by decide⟩ : Fits 56 64 276).read s.setup.stack
  have field (off addr bits : Nat) (sum : 56+off=addr) (fit : Fits off (bits/8) 64) :
      memLoad k (word w 4+BitVec.ofNat 64 addr) bits = memLoad m (word v 4+BitVec.ofNat 64 addr) bits := by
    have atOffset : word v 4+BitVec.ofNat 64 addr = (word v 4+56)+BitVec.ofNat 64 off := by
      subst addr; rw [BitVec.ofNat_add,BitVec.add_assoc]; rfl
    rw [sp,atOffset]
    exact p.fields.field frame s.matrix.injective read fit
  have base : Projection.Classifier.transformer w k = Projection.Classifier.transformer v m :=
    field 0 56 64 rfl ⟨by decide,by decide⟩
  have desc : Site.classifier.descriptor w k = Site.classifier.descriptor v m :=
    field 56 112 64 rfl ⟨by decide,by decide⟩
  have dim : Site.classifier.lengthArg w k = Site.classifier.lengthArg v m :=
    field 36 92 32 rfl ⟨by decide,by decide⟩
  have cfg (off bits : Nat) (fit : Fits off (bits/8) 248) :
      memLoad k (Projection.Classifier.transformer w k+BitVec.ofNat 64 off) bits =
      memLoad m (Projection.Classifier.transformer v m+BitVec.ofNat 64 off) bits := by
    rw [base]; exact p.transformer.field frame s.matrix.injective s.transformer fit
  have logits : memLoad k (Projection.Classifier.transformer w k+240) 64 = memLoad m (Projection.Classifier.transformer v m+240) 64 :=
    cfg 240 64 ⟨by decide,by decide⟩
  have weight : memLoad k (Projection.Classifier.transformer w k+128) 64 = memLoad m (Projection.Classifier.transformer v m+128) 64 :=
    cfg 128 64 ⟨by decide,by decide⟩
  have matrix : classifierMatrix w k file q scale = classifierMatrix v m file q scale := by
    unfold classifierMatrix; rw [sp,desc,weight,logits]
  have layout : Site.classifier.layout w k q scale = Site.classifier.layout v m q scale := by
    unfold Site.layout
    simp only [Site.input,sp,x,desc]
  have push : Site.classifier.setupWrites w = Site.classifier.setupWrites v := by
    simp only [Site.setupWrites,Site.spills,sp]
  have writes : classifierWrites w k q scale = classifierWrites v m q scale := by
    unfold classifierWrites; rw [push,layout]
  have group : Outside (Matmul.groupSize Img.place_matmul,4) W := by
    rw [Matmul.Frozen.gsAddress,← Quantize.Frozen.gsAddress.2]; exact p.group
  refine ⟨?_,matrix,writes⟩
  constructor
  · exact ⟨sp.symm ▸ frame.readable s.setup.stack,dim.trans s.setup.size,by intro h; exact (h rfl).elim,
      by intro h; cases h⟩
  · rw [layout]; exact s.quant.after frame p.input p.group
  · rw [desc,push]; exact s.quantInput
  · rw [push]; exact s.quantGroup
  · rw [matrix]; exact s.matrix.after frame p.input p.weight group
  · rw [sp,writes]; exact s.frameField
  · rw [base]; exact frame.readable s.transformer
  · rw [base,writes]; exact s.transformerApart
  · exact (cfg 20 32 ⟨by decide,by decide⟩).trans s.vocab
  · rw [desc,writes]; exact s.matrixInput
  · rw [matrix,writes]; exact s.matrixWeight
  · rw [writes]; exact s.matrixGroup
  · rw [sp]; exact s.saved.kept frame s.matrix.injective p.saved
  · rw [sp,writes]; exact s.savedApart
  · rw [sp,matrix]; exact s.logitsApart

end ProvableZdr.Llama2c.Compute.Forward.Quantization
