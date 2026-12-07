import ProvableZdr.Llama2c.Musl.Fmt.Print.DryExit
import ProvableZdr.Llama2c.Img.Evals259

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan

/-- At a delimiter the scan leaves both R12 and RBX pointing to it.
The second percent test peeks one byte ahead only for a percent. -/
theorem delimiter {v m p b N Q}
    (ptr : v[12].get 64 = p) (al : (v[0].get 64).setWidth 8 = b)
    (read : Readable m p 1) (byte : memLoad m p 8 = b)
    (end_ : b = 0#8 ∨ b = 37#8 ∧ Readable m (p + 1#64) 1 ∧ memLoad m (p + 1#64) 8 ≠ 37#8)
    (next : ∀ w, ScanRegs v w → word w 12 = p → word w 3 = p →
      Scan.Runs N (block 9 Fn.printf_core.b9 w m) Q) :
    Scan.Runs (80 + N) (block 3 Fn.printf_core.b3 v m) Q := by
  rcases end_ with rfl | ⟨rfl, rd, other⟩
  · apply Scan.Runs.mono
    core_step Fn.printf_core.b3_eval [al]
    core_step Fn.printf_core.b5_eval []
    core_step Fn.printf_core.b7_eval [ptr, read, byte]
    exact next _ ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ ptr rfl
    omega
  · apply Scan.Runs.mono
    core_step Fn.printf_core.b3_eval [al]
    core_step Fn.printf_core.b4_eval [al]
    core_step Fn.printf_core.b5_eval []
    core_step Fn.printf_core.b7_eval [ptr, read, byte]
    core_step Fn.printf_core.b8_eval [ptr, rd, other]
    exact next _ ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ ptr rfl
    omega

end ProvableZdr.Llama2c.Musl.Fmt.Print
