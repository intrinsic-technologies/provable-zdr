import ProvableZdr.Llama2c.Musl.Fmt.Print.Precision

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan

attribute [local irreducible] X86Proofs.memStore

abbrev decimalBodyMem (m : KernelData) (B : BitVec 64) (l sign : Nat) :=
  memStore (memStore m (B+136#64) (u32 l)) (B+112#64) (u32 (l+sign))

/-- The no-width decimal path adds the minimum digit for zero, checks
the prefix against INT_MAX, and saves the total for the common output path. -/
theorem decimalBody {v m B p l sign} (fr : Region m B 336) (bp : v[5].get 64=B+320#64)
    (prec : memLoad m (B+136#64) 32=0xffffffff#32)
    (ptr : v[14].get 64=p-u64 l) (end_ : v[10].get 64=p) (prefix_ : v[9].get 64=u64 sign)
    (z : Bool) (extra : (v[0].get 64).setWidth 8=if z then 1#8 else 0#8)
    (fits : l+z.toNat+sign≤intMax) :
    Walk (16+(16+0)) (block 153 Fn.printf_core.b153 v m) 155 Fn.printf_core.b155
      (fun w m' => LoopRegs v w ∧ m'=decimalBodyMem m B (l+z.toNat) sign ∧ w[3]=v[3] ∧
        w[8]=v[8] ∧ w[9]=v[9] ∧ w[10].get 64=u64 l ∧ w[11]=v[11] ∧ w[13]=v[13] ∧ w[14]=v[14]) := by
  let digits := l+z.toNat
  have fd : digits≤intMax := by dsimp [digits]; omega
  have fs : sign≤intMax := by omega
  have fl : l≤intMax := by omega
  have minus : p-(p-u64 l)=u64 l := by bv_omega
  have extend : (if z then 1#8 else 0#8).setWidth 64=u64 z.toNat := by cases z <;> rfl
  have add : u64 z.toNat + u64 l = u64 digits := by rw [←BitVec.ofNat_add,Nat.add_comm]
  have positive : ¬(u64 digits).toInt < -1 := by rw [signed64 fd]; change ¬(digits : Int) < -1; omega
  have ordered : ¬(u64 digits).toInt < (u64 l).toInt := by
    rw [signed64 fd,signed64 fl]; change ¬(digits : Int) < (l : Int); dsimp [digits]; omega
  have room : ¬(u32 (intMax-sign)).toInt < (u32 digits).toInt := by
    rw [signed32 (by omega),signed32 fd]; change ¬((intMax-sign : Nat) : Int) < digits; dsimp [digits]; omega
  have orderedBool : (u64 l == u64 digits || decide ((u64 l).toInt < (u64 digits).toInt))=true := by
    cases z
    · simp [digits]
    · have lt : (u64 l).toInt < (u64 digits).toInt := by
        rw [signed64 fl,signed64 fd]; change (l : Int)<↑(l+1); omega
      simp [lt]
  have sum : u32 digits + u32 sign = u32 (digits+sign) := (BitVec.ofNat_add ..).symm
  emit_step Fn.printf_core.b153_eval [bp,fr.rdL,fr.wrL,prec,ptr,end_,prefix_,extra,minus,extend,add,
    positive,narrowCount,extendCount fd,widenCount fd,ordered,orderedBool,countRoom fs,room]
  emit_step Fn.printf_core.b154_eval [bp,fr.rdL,fr.wrL,fr.hitL,prefix_,narrowCount,sum]
  exact Walk.here ⟨⟨rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end ProvableZdr.Llama2c.Musl.Fmt.Print
