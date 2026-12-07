import Hkdf.Proofs.Common.Pad.Layout
import X86Proofs.Refine.Lemma.Store

namespace Hkdf.Proofs.Common.Pad

open Prelude X86 X86.Machine X86.UserProcess X86Proofs
open Hkdf.Spec.Program Hkdf.Proofs.Common

abbrev regions (pointer : BitVec 64) : Vector MemoryRegion 1 := #v[⟨pointer.toNat, 64⟩]

theorem address_nat {pointer : BitVec 64} (low : pointer.toNat + 64 ≤ 2^32)
    {index : Nat} (within : index < 64) :
    (pointer + BitVec.ofNat 64 index).toNat = pointer.toNat + index := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show index < 2^64 by omega), Nat.mod_eq_of_lt (by omega)]

theorem writesWithin {pointer : BitVec 64} (low : pointer.toNat + 64 ≤ 2^32) :
    WritesWithin (components pointer) (regions pointer) := by
  intro component member address covered
  simp only [components, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact covered.elim
  · exact covered.elim
  · obtain ⟨i, hi, rfl⟩ := covered
    refine ⟨⟨pointer.toNat, 64⟩, by simp [regions], ?_⟩
    rw [address_nat low hi]
    change pointer.toNat ≤ pointer.toNat + i ∧ pointer.toNat + i < pointer.toNat + 64
    constructor <;> omega
  · exact covered.elim

theorem agrees_trans {s t u : RamState} {pointer : BitVec 64}
    (left : AgreesExcept (components pointer) s t)
    (right : AgreesExcept (components pointer) t u) :
    AgreesExcept (components pointer) s u :=
  (left.trans right).mono (by intro c hc; exact (List.mem_append.mp hc).elim id id)

end Hkdf.Proofs.Common.Pad
