import P256.Spec.Operations
import Standards.RFC.HMAC
import P256.Proofs.Program.ScalarFrame.Memory
import P256.Proofs.Program.Entry
import X86Proofs.Program.Compose

set_option autoImplicit false

namespace P256.Proofs.HMAC.Key

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines Prelude X86 X86.Machine X86.UserProcess X86Proofs
open P256.Proofs.Program

variable [Bindings] {s t : RamState} {boundary : ReturnBoundary} {key : ByteArray}

theorem stack_code_apart {entry : BitVec 64} {inputBytes outputBytes reserve : Nat}
    (pre : CalleePre s boundary entry inputBytes outputBytes reserve)
    {offset len codeOffset codeLen : Nat}
    (hoff : offset ≤ reserve) (hlen : len ≤ offset + 8)
    (hcode : codeOffset + codeLen ≤ 118431) :
    RangeApart (stackPtr s - BitVec.ofNat 64 offset) len
      (Extracted.textAddress + BitVec.ofNat 64 codeOffset) codeLen := by
  intro i hi j hj he
  apply pre.avoids (Stack.region s reserve) (by simp) _
    (ScalarFrame.stack_contains pre hoff hlen ⟨i, hi, rfl⟩) (.inl ?_)
  rw [he, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact inProgram_of_textOffset (codeOffset + j) (by omega)

end P256.Proofs.HMAC.Key
