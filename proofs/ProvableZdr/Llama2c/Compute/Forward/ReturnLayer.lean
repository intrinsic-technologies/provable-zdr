import ProvableZdr.Llama2c.Compute.Forward.RMSNorm.Final
import ProvableZdr.Llama2c.Compute.Forward.Quantization.Classifier.Preserve

namespace ProvableZdr.Llama2c.Compute.Forward
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open Scores (atBlock)
set_option maxRecDepth 16000

/-- Run final normalization after the thirty-second layer, quantize x, classify
    all vocabulary rows, and return logits to the caller of forward. All inputs
    refer to the memory at the final-layer exit. -/
theorem returnFromFinalLayer {v m c file q scale} (norm : RMSNorm.Final.Space v m)
    (classifier : Quantization.ClassifierSpace v m c file q scale)
    (protect : Quantization.Protected v m file q scale (RMSNorm.Final.writes (word v 4) (word v 14)))
    (bound : word v 9 = 4095) (mx : MxcsrMasked v) (ctrl : savedControls v = savedControls c.args) :
    ∃ o, ExecWithin Img.image 262872465 (atBlock 188 (b188 Img.place_forward) v m) o ∧
      c.Returns o ∧ word o.values 0 = (Quantization.classifierMatrix v m file q scale).out ∧
      KeptBytes m o.store (RMSNorm.Final.writes (word v 4) (word v 14) ++
        (Quantization.classifierWrites v m q scale ++ (Quantization.classifierMatrix v m file q scale).writes)) := by
  obtain ⟨a,k,start,sp,x,_,_,_,control,frame⟩ := RMSNorm.Final.normalize norm bound mx
  obtain ⟨ready,matrix,quant⟩ := classifier.after frame protect sp x
  obtain ⟨o,finish,abi,logits,writes⟩ := Quantization.classify ready (MxcsrMasked.of_saved control mx) (control.trans ctrl)
  rw [matrix] at logits writes
  rw [quant] at writes
  exact ⟨o,(start.exec finish).mono (by decide),abi,logits,frame.trans writes⟩

end ProvableZdr.Llama2c.Compute.Forward
