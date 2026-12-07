import ProvableZdr.Gate.Proof.Crypto.Hkdf.ShortCopy
import ProvableZdr.Gate.Proof.Crypto.Hkdf.KeyReturn

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge Hkdf.Spec.Program Spec.Gate
open Hkdf.Proofs Hkdf.Proofs.Common.Machine
attribute [local instance] bodyBindings

/-- The key helper passes an eight-byte-aligned destination to memcpy. Each
zero-count REP still takes one step. -/
def shortMemcpySteps (n : Nat) : Nat :=
  7 + 1 + 3 + max (n/8) 1 + 2 + max (n%8) 1 + 1

theorem memcpyStepsOfAligned {copy : RamState} (size : Nat) (aligned : (copy.regValue .rdi).toNat % 8 = 0) :
    Common.Memory.memcpySteps copy size = shortMemcpySteps size := by
  have head : Common.Memory.memcpyHead copy size = 0 := by simp [Common.Memory.memcpyHead,aligned]
  simp [Common.Memory.memcpySteps,head,shortMemcpySteps]

theorem ShortCopy.alignedSteps {root b key depth base} (c : ShortCopy root b key depth base) :
    Common.Memory.memcpySteps c.copy key.size = shortMemcpySteps key.size := by
  have sub : (stackPtr c.helper - 376).toNat = (stackPtr c.helper).toNat - 376 := by
    simpa only [BitVec.ofNat_eq_ofNat] using
      Key.stack_sub_toNat c.ctx.toCalleePre (offset := 376) (by decide)
  have room : 720 ≤ (stackPtr c.helper).toNat := c.ctx.stack.2.2.1
  have align : (stackPtr c.helper).toNat % 16 = 8 := c.ctx.stack.2.2.2
  have aligned : ((stackPtr c.helper).toNat - 376) % 8 = 0 := by omega
  apply memcpyStepsOfAligned
  rw [c.localBlock,Key.blockAddress,sub]
  exact aligned

end ProvableZdr.Gate.Proof.Crypto.HkdfRows
