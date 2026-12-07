import ProvableZdr.Llama2c.Musl.Fmt.Print.DigitStep

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan

attribute [local irreducible] X86Proofs.memStore

private theorem smallTest : ∀ d : Fin 10, (decide ((u64 d.val).toNat < 9) || (u64 d.val == 9#64)) = true := by
  decide +kernel

/-- A zero magnitude produces no digits in the scratch buffer. The common
formatting tail subsequently emits its one required padding byte. -/
theorem digitZero {v m} (zero : v[1].get 64=0#64) :
    Walk (16+(16+0)) (block 146 Fn.printf_core.b146 v m) 149 Fn.printf_core.b149
      (fun w m' => DigitRegs v w ∧ m'=m ∧ w[14]=v[14]) := by
  emit_step Fn.printf_core.b146_eval [zero]
  emit_step Fn.printf_core.b147_eval [zero]
  exact Walk.here ⟨⟨⟨rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩

/-- The last nonzero digit is written without a multiply. -/
theorem digitLast {v m p n} (small : n<10) (nz : 0<n) (src : v[1].get 64=u64 n)
    (ptr : v[14].get 64=p) (wr : Writable code m (p-1#64) 1) :
    Walk (16+(16+(16+0))) (block 146 Fn.printf_core.b146 v m) 149 Fn.printf_core.b149
      (fun w m' => DigitRegs v w ∧ w[14].get 64=p-1#64 ∧ m'=memStore m (p-1#64) (digit n).toBitVec) := by
  have skip := smallTest ⟨n,small⟩
  change (decide ((u64 n).toNat < 9) || (u64 n == 9#64))=true at skip
  have pos : u64 n ≠ 0#64 := by
    intro z; have eq := congrArg BitVec.toNat z
    change n % 2^64 = 0 at eq; rw [Nat.mod_eq_of_lt (by omega)] at eq; omega
  have byte : ∀ d : Fin 10, (((u64 d.val+48#64).setWidth 32).setWidth 8)=(digit d.val).toBitVec := by decide +kernel
  have b := byte ⟨n,small⟩
  emit_step Fn.printf_core.b146_eval [src,skip]
  emit_step Fn.printf_core.b147_eval [src,pos]
  emit_step Fn.printf_core.b148_eval [src,ptr,wr,b]
  refine Walk.here ⟨⟨⟨rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,?_⟩
  rfl

end ProvableZdr.Llama2c.Musl.Fmt.Print
