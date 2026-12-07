import ProvableZdr.Llama2c.Musl.Fmt.Print.EmitLiteral
import ProvableZdr.Llama2c.Musl.Fmt.Print.Delimiter

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan

/-- The scan stops on a NUL or an ordinary release directive. In the latter
case the lookahead is the conversion letter, so the doubled-percent loop is
skipped. RBX receives the cursor that survives the subsequent write. -/
theorem emitDelimiter {v m p b} (ptr : v[12].get 64 = p) (al : (v[0].get 64).setWidth 8 = b)
    (read : Readable m p 1) (byte : memLoad m p 8 = b)
    (end_ : b = 0#8 ∨ b = 37#8 ∧ Readable m (p + 1#64) 1 ∧ memLoad m (p+1#64) 8 ≠ 37#8) :
    Walk 80 (block 3 Fn.printf_core.b3 v m) 9 Fn.printf_core.b9
      (fun w m' => ScanRegs v w ∧ m'=m ∧ word w 12=p ∧ word w 3=p) := by
  rcases end_ with rfl | ⟨rfl,rd,other⟩
  · suffices h : Walk (16+(16+(16+0))) _ _ _ _ from
      (by obtain ⟨w,k,path,ok⟩ := h; exact ⟨w,k,path.mono (by decide),ok⟩)
    emit_step Fn.printf_core.b3_eval [al]
    emit_step Fn.printf_core.b5_eval []
    emit_step Fn.printf_core.b7_eval [ptr,read,byte]
    exact Walk.here ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,ptr,rfl⟩
  · change Walk (16+(16+(16+(16+(16+0))))) _ _ _ _
    emit_step Fn.printf_core.b3_eval [al]
    emit_step Fn.printf_core.b4_eval [al]
    emit_step Fn.printf_core.b5_eval []
    emit_step Fn.printf_core.b7_eval [ptr,read,byte]
    emit_step Fn.printf_core.b8_eval [ptr,rd,other]
    exact Walk.here ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,ptr,rfl⟩

end ProvableZdr.Llama2c.Musl.Fmt.Print
