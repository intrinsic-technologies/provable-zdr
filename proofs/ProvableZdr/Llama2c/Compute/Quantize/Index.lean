import ProvableZdr.Llama2c.Compute.Quantize.Memory
import X86Proofs.Refine.Lemma.Norm

namespace ProvableZdr.Llama2c.Compute.Quantize
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs

def atBlock (j : Nat) (body : Body KernelData) (v : Regs) (m : KernelData) : Thread KernelData :=
  ⟨"quantize",j,0,⟨v,body,m⟩,[]⟩

structure GroupRegs (b : Buffers) (g : Nat) (v : Regs) : Prop where
  sp : word v 4 = b.sp
  group : word v 5 = BitVec.ofNat 64 g
  group64 : word v 12 = BitVec.ofNat 64 g
  input : word v 13 = b.input
  desc : word v 14 = b.descriptor

def dataIndex (v : Regs) : BitVec 64 :=
  BitVec.signExtend 64 (BitVec.setWidth 32 ((BitVec.setWidth 64
    (BitVec.setWidth 32 (word v 1) * BitVec.setWidth 32 (word v 5))) + word v 15))

theorem positive32 {x : Nat} (small : x < 2^31) : (BitVec.ofNat 32 x).msb = false := by
  apply BitVec.msb_eq_false_iff_two_mul_lt.mpr
  rw [BitVec.toNat_ofNat]; omega

theorem dataIndex_eq {b : Buffers} {g i v} (regs : GroupRegs b g v) (gs : word v 1 = 64)
    (counter : word v 15 = BitVec.ofNat 64 i) (bound : g < 172) (inside : i < 64) :
    dataIndex v = BitVec.ofNat 64 (64*g+i) := by
  unfold dataIndex
  rw [regs.group,gs,counter,BitVec.setWidth_ofNat_of_le (by decide)]
  change BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.setWidth 64
    (BitVec.ofNat 32 64 * BitVec.ofNat 32 g) + BitVec.ofNat 64 i)) = _
  rw [← BitVec.ofNat_mul, BitVec.setWidth_ofNat_of_le_of_lt (by decide) (by omega),
    ← BitVec.ofNat_add,BitVec.setWidth_ofNat_of_le (by decide),BitVec.signExtend_eq_setWidth_of_msb_false
    (positive32 (by omega)),BitVec.setWidth_ofNat_of_le_of_lt (by decide) (by omega)]

theorem nextCounter {i : Nat} (inside : i < 64) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 i) + 1) = BitVec.ofNat 64 (i+1) := by
  rw [BitVec.setWidth_ofNat_of_le (by decide)]
  change BitVec.setWidth 64 (BitVec.ofNat 32 i + BitVec.ofNat 32 1) = _
  rw [← BitVec.ofNat_add,BitVec.setWidth_ofNat_of_le_of_lt (by decide) (by omega)]

theorem stillInGroup (i : Nat) (inside : i < 64) :
    let flags := cmpSpec (64 : BitVec 32) (BitVec.setWidth 32 (BitVec.ofNat 64 (i+1)))
    (!(flags.ZF || (flags.SF != flags.OF))) = decide (i+1 < 64) := by
  dsimp only
  rw [BitVec.setWidth_ofNat_of_le (by decide), cmpSpec_ZF, X86Proofs.Refine.cmpSpec_lt,
    X86Proofs.Refine.beq_or_toInt_lt]
  have small := positive32 (by omega : i+1 < 2^31)
  rw [BitVec.toInt_eq_toNat_of_msb small,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  change (!decide ((64 : Int) ≤ (↑(i+1) : Int))) = _
  rw [Bool.eq_iff_iff]
  simp only [Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
  omega

end ProvableZdr.Llama2c.Compute.Quantize
