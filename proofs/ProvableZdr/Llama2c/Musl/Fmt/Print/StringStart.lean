import ProvableZdr.Llama2c.Musl.Fmt.Print.EmitHead
import ProvableZdr.Llama2c.Img.Evals277
import ProvableZdr.Llama2c.Img.Evals278

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan

/-- With a nonnull %s argument and unspecified precision, musl calls
strnlen at INT_MAX. The null-pointer fallback is never selected. -/
theorem stringStart {m v B p} (fr : Region m B 336) (bp : v[5].get 64=B+320#64)
    (arg : memLoad m (B+192#64) 64=p) (nonnull : p≠0#64)
    (precision : memLoad m (B+136#64) 32=0xffffffff#32) :
    Walk (16+(16+0)) (block 169 Fn.printf_core.b169 v m) 170 Fn.printf_core.b170
      (fun w m' => LoopRegs v w ∧ m'=m ∧ w[14].get 64=p ∧ w[8]=v[8] ∧ w[11]=v[11] ∧
        w[3]=v[3] ∧ w[12]=v[12] ∧ w[13]=v[13]) := by
  emit_step Fn.printf_core.b169_eval [bp,fr.rdL,arg,nonnull]
  emit_step Fn.printf_core.b164_eval [bp,fr.rdL,precision]
  exact Walk.here ⟨⟨rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end ProvableZdr.Llama2c.Musl.Fmt.Print
