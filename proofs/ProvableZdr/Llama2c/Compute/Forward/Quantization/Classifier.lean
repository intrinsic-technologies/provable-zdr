import ProvableZdr.Llama2c.Compute.Forward.Quantization.Sites
import ProvableZdr.Llama2c.Compute.Forward.Return

namespace ProvableZdr.Llama2c.Compute.Forward.Quantization
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open Scores (atBlock)
open Projection (Outside)
set_option maxRecDepth 18000
set_option maxHeartbeats 900000

def classifierMatrix (v : Regs) (m : KernelData) (file q scale : BitVec 64) : Projection.Matrix :=
  ⟨.classifier,0,file,q,scale,Site.classifier.descriptor v m,
    memLoad m (Projection.Classifier.transformer v m+128) 64,
    memLoad m (Projection.Classifier.transformer v m+240) 64,word v 4⟩

def classifierWrites (v : Regs) (m : KernelData) (q scale : BitVec 64) :=
  Site.classifier.setupWrites v ++ (Site.classifier.layout v m q scale).writes

structure ClassifierSpace (v : Regs) (m : KernelData) (c : Call) (file q scale : BitVec 64) : Prop where
  setup : Setup .classifier v m
  quant : Space Img.image.code Img.place_quantize m (Site.classifier.layout v m q scale)
  quantInput : Outside (Site.classifier.descriptor v m,16) (Site.classifier.setupWrites v)
  quantGroup : Outside (Quantize.groupSize Img.place_quantize,4) (Site.classifier.setupWrites v)
  matrix : Projection.MemoryPre Img.image.code Img.place_matmul m (classifierMatrix v m file q scale)
  frameField : Outside (word v 4+56,8) (classifierWrites v m q scale)
  transformer : Readable m (Projection.Classifier.transformer v m) 248
  transformerApart : Outside (Projection.Classifier.transformer v m,248) (classifierWrites v m q scale)
  vocab : memLoad m (Projection.Classifier.transformer v m+20) 32 = 32000
  matrixInput : Outside (Site.classifier.descriptor v m,16) (classifierWrites v m q scale)
  matrixWeight : Outside ((classifierMatrix v m file q scale).weightDesc,16) (classifierWrites v m q scale)
  matrixGroup : Outside (Matmul.groupSize Img.place_matmul,4) (classifierWrites v m q scale)
  saved : Return.Saved c m (word v 4)
  savedApart : Outside (word v 4+312,56) (classifierWrites v m q scale)
  logitsApart : NumDisjoint (word v 4+312,56) ((classifierMatrix v m file q scale).out,128000)

/-- Quantize the normalized 4,096-float vector, execute the complete classifier
    and return the logits pointer through forward's hardware return address. -/
theorem classify {v m c file q scale} (s : ClassifierSpace v m c file q scale)
    (mx : MxcsrMasked v) (ctrl : savedControls v = savedControls c.args) :
    ∃ o, ExecWithin Img.image 262838576 (atBlock 206 (b206 Img.place_forward) v m) o ∧
      c.Returns o ∧ word o.values 0 = (classifierMatrix v m file q scale).out ∧
      KeptBytes m o.store (classifierWrites v m q scale ++ (classifierMatrix v m file q scale).writes) := by
  let l := classifierMatrix v m file q scale
  obtain ⟨a,k,quant,sp,regs,frame,_⟩ := run .classifier s.setup s.quant s.quantInput s.quantGroup mx
  have rd : Readable m (word v 4+56) 8 := (⟨by decide,by decide⟩ : Fits 56 8 276).read s.setup.stack
  have base : Projection.Classifier.transformer a k = Projection.Classifier.transformer v m := by
    unfold Projection.Classifier.transformer
    rw [sp]
    exact frame.load_disj (n := 64) s.matrix.injective rd.1 s.frameField
  have field (off bits : Nat) (h : Fits off (bits/8) 248) :
      memLoad k (Projection.Classifier.transformer a k+BitVec.ofNat 64 off) bits =
      memLoad m (Projection.Classifier.transformer v m+BitVec.ofNat 64 off) bits := by
    rw [base]; exact s.transformerApart.field frame s.matrix.injective s.transformer h
  have logits : memLoad k (Projection.Classifier.transformer a k+240) 64 = l.out :=
    field 240 64 ⟨by decide,by decide⟩
  have wd : memLoad k (Projection.Classifier.transformer a k+128) 64 = l.weightDesc :=
    field 128 64 ⟨by decide,by decide⟩
  have desc : word a 15 = Site.classifier.descriptor v m := regs.r15
  have layout : Projection.Classifier.matrix a k file q scale = l := by
    unfold Projection.Classifier.matrix
    rw [desc,logits,wd,sp]
    rfl
  have set : Projection.Classifier.Setup a k := by
    have vocab := (field 20 32 ⟨by decide,by decide⟩).trans s.vocab
    refine ⟨sp.symm ▸ frame.readable rd,?_,?_,?_,vocab,?_⟩
    · rw [base]; exact frame.readable ((⟨by decide,by decide⟩ : Fits 240 8 248).read s.transformer)
    · rw [base]; exact frame.readable ((⟨by decide,by decide⟩ : Fits 128 8 248).read s.transformer)
    · rw [base]; exact frame.readable ((⟨by decide,by decide⟩ : Fits 20 4 248).read s.transformer)
    · rw [regs.bp]
      change ((Site.classifier.lengthArg v m).setWidth 64).setWidth 32 = 4096
      rw [s.setup.size]; decide
  have mem : Projection.MemoryPre Img.image.code Img.place_matmul k (Projection.Classifier.matrix a k file q scale) := by
    rw [layout]; exact s.matrix.after frame s.matrixInput s.matrixWeight s.matrixGroup
  obtain ⟨o,finish,abi,ret,writes⟩ := Return.classifier set mem (MxcsrMasked.of_saved regs.controls mx)
    (regs.controls.trans ctrl) (sp.symm ▸ s.saved.kept frame s.matrix.injective s.savedApart)
    (by rw [layout,sp]; exact s.logitsApart)
  rw [layout] at ret writes
  exact ⟨o,(quant.exec finish).mono (by decide),abi,ret,frame.trans writes⟩

end ProvableZdr.Llama2c.Compute.Forward.Quantization
