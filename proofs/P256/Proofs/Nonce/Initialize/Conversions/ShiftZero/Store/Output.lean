import P256.Proofs.Nonce.Initialize.Conversions.ShiftZero.Frame
import P256.Proofs.Common.Memory.Readable
import P256.Proofs.Field.Representation

set_option autoImplicit false

namespace P256.Proofs.Nonce.Initialize.Conversions.ShiftZero.Store

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines Prelude X86 X86.Machine X86.UserProcess X86Proofs
open P256.Proofs.Program P256.Proofs.Field
open P256.Proofs.SecretKeyFromBytes.Scalar

theorem store_memLoad_apart {s t : RamState} {a b : BitVec 64}
    (h : AgreesExcept [.mem a 8, .rip] s t) (apart : RangeApart a 8 b 8) :
    (Operand.mem b : Operand 64).read t = (Operand.mem b : Operand 64).read s := by
  apply memLoad_congr
  intro j hj
  apply congrArg (fun o : Option UInt8 => o.getD 0)
  apply h.byte
  intro c hc hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · obtain ⟨i, hi, he⟩ := hv
    exact apart i hi j hj he.symm
  · exact hv.elim

end P256.Proofs.Nonce.Initialize.Conversions.ShiftZero.Store
