import ProvableZdr.Llama2c.Musl.Fmt.Print.Signed
import ProvableZdr.Llama2c.Musl.Fmt.Print.Compare
import ProvableZdr.Llama2c.Img.Evals276

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan

/-- Integer precision defaults to one. The frozen binary sets AL when the
argument is zero and passes this extra digit to the padding calculation. -/
theorem defaultPrecision {v m B} (fr : Region m B 336) (bp : v[5].get 64=B+320#64)
    (prec : memLoad m (B+136#64) 32=0xffffffff#32) (explicit : memLoad m (B+96#64) 32=0)
    (explicitByte : memLoad m (B+96#64) 8=0) (flags : v[13].get 64=0) (z : Bool) (zero : (memLoad m (B+192#64) 64 == 0#64)=z) :
    Walk (16+(16+(16+0))) (block 149 Fn.printf_core.b149 v m) 153 Fn.printf_core.b153
      (fun w m' => LoopRegs v w ∧ m'=m ∧ w[3]=v[3] ∧ w[8]=v[8] ∧ w[9]=v[9] ∧
        w[10]=v[10] ∧ w[11]=v[11] ∧ w[13].get 64=0 ∧ w[14]=v[14] ∧
        (w[0].get 64).setWidth 8=if z then 1#8 else 0#8) := by
  emit_step Fn.printf_core.b149_eval [bp,fr.rdL,prec]
  emit_step Fn.printf_core.b150_eval [bp,fr.rdL,explicitByte]
  emit_step Fn.printf_core.b151_eval [bp,fr.rdL,prec,explicit,flags,zero]
  refine Walk.here ⟨⟨rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  dsimp only [Vector.getElem_mk,List.getElem_toArray,List.getElem_cons_succ,
    List.getElem_cons_zero,value_get_mk]
  cases z <;> simp_all <;> rfl

end ProvableZdr.Llama2c.Musl.Fmt.Print
