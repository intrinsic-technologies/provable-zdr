import ProvableZdr.Llama2c.Musl.Fmt.Print.DigitStep
import ProvableZdr.Llama2c.Img.Evals274

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan

theorem magnitudeBound (x : BitVec 32) : x.toInt.natAbs ≤ 2^31 := by
  have lo := BitVec.le_toInt x
  have hi := BitVec.toInt_lt (x:=x)
  change -(2^31 : Int) ≤ x.toInt at lo
  change x.toInt < (2^31 : Int) at hi
  cases h : x.toInt with
  | ofNat n => rw [h] at hi; change (n : Int) < (2^31 : Int) at hi; change n ≤ 2^31; omega
  | negSucc n => rw [h] at lo; change n+1 ≤ 2^31; omega

private theorem positiveVal (x : BitVec 32) (positive : 0≤x.toInt) :
    x.signExtend 64=u64 x.toInt.natAbs := by
  unfold BitVec.signExtend
  rw [← Int.natAbs_of_nonneg positive]
  rfl

private theorem negativeVal (x : BitVec 32) (neg : x.toInt<0) :
    -(x.signExtend 64)=u64 x.toInt.natAbs := by
  unfold BitVec.signExtend
  rw [← BitVec.ofInt_neg,← Int.ofNat_natAbs_of_nonpos (Int.le_of_lt neg)]
  rfl

private theorem plusPC : place_printf_core.pc Fn.printf_core.code 480 = 0x409b60#64 := by decide +kernel
private theorem plusDisp : place_printf_core.rel32 Fn.printf_core.code 10 = 0x95c3#32 := by decide +kernel
private theorem minusPC : place_printf_core.pc Fn.printf_core.code 495 = 0x409ba7#64 := by decide +kernel
private theorem minusDisp : place_printf_core.rel32 Fn.printf_core.code 11 = 0x957b#32 := by decide +kernel

abbrev magnitudeMem (m : KernelData) (B : BitVec 64) (x : BitVec 32) :=
  if x.toInt<0 then
    memStore (memStore m (B+192#64) (u64 x.toInt.natAbs)) (B+64#64) 0x413129#64
  else memStore (memStore m (B+64#64) 0x41312a#64) (B+64#64) 0x413129#64

/-- Blocks 138 through 143 choose the sign byte count and set up the
unsigned magnitude, including the signed minimum. The digit buffer ends
at offset 232 in the core frame. -/
theorem signedStart {m v B} (x : BitVec 32) (fr : Region m B 336) (bp : v[5].get 64=B+320#64)
    (arg : memLoad m (B+192#64) 64=x.signExtend 64) (zero : v[12].get 64=0#64)
    (flags : v[13].get 64=0#64) :
    Walk 64 (block 138 Fn.printf_core.b138 v m) 146 Fn.printf_core.b146
      (fun w m' => LoopRegs v w ∧ m'=magnitudeMem m B x ∧ word w 1=u64 x.toInt.natAbs ∧
        word w 6=reciprocal ∧ word w 9=(if x.toInt<0 then 1 else 0) ∧
        word w 14=B+232#64 ∧ word w 10=B+232#64 ∧ w[3]=v[3] ∧ w[8]=v[8] ∧
        w[11]=v[11] ∧ w[12]=v[12] ∧ w[13]=v[13]) := by
  have sign : (x.signExtend 64).msb=decide (x.toInt<0) := by
    rw [BitVec.msb_eq_toInt,BitVec.toInt_signExtend_of_le (by decide : 32≤64)]
  by_cases neg : x.toInt<0
  · suffices h : Walk (16+(16+(16+0))) _ _ _ _ from
      (by obtain ⟨w,k,e,p⟩ := h; exact ⟨w,k,e.mono (by decide),p⟩)
    have value := negativeVal x neg
    emit_step Fn.printf_core.b138_eval [bp,fr.rdL,arg,sign,neg]
    emit_step Fn.printf_core.b142_eval [bp,fr.wrL,minusPC,minusDisp,value]
    emit_step Fn.printf_core.b143_eval [bp]
    refine Walk.here ⟨⟨rfl,rfl,rfl,rfl⟩,?_,rfl,rfl,?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    all_goals try simp only [magnitudeMem,neg,↓reduceIte]
    all_goals rfl
  · change Walk (16+(16+(16+(16+0)))) _ _ _ _
    have value := positiveVal x (Int.le_of_not_gt neg)
    emit_step Fn.printf_core.b138_eval [bp,fr.rdL,arg,sign,neg]
    emit_step Fn.printf_core.b139_eval [bp,fr.wrL,plusPC,plusDisp,flags]
    emit_step Fn.printf_core.b140_eval [bp,fr.wrL,flags,zero]
    emit_step Fn.printf_core.b143_eval [bp,value]
    refine Walk.here ⟨⟨rfl,rfl,rfl,rfl⟩,?_,?_,rfl,?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    all_goals try simp only [magnitudeMem,neg,↓reduceIte]
    all_goals rfl

end ProvableZdr.Llama2c.Musl.Fmt.Print
