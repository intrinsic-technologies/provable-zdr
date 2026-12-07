import Hkdf.Proofs.ExpandFromPrk.Pack
import Hkdf.Proofs.Common.HmacLayout

set_option autoImplicit false

namespace Hkdf.Proofs.ExpandFromPrk.Pack
open Prelude X86 X86.Machine X86.UserProcess X86Proofs
open Hkdf.Proofs.Common Hkdf.Proofs.Common.SHA256

theorem packed_bytes {s u : RamState} (effect : (layoutEffect s).Holds s u)
    (source : MemReadable s (rspOf s + 8) 80)
    (destination : MemReadable u (rspOf s + 104) 80) :
    ∀ i < 80, u.external[rspOf s + 104 + BitVec.ofNat 64 i]? =
      s.external[rspOf s + 8 + BitVec.ofNat 64 i]? := by
  have stores := effect.writes
  simp only [layoutEffect, Write.AllHold, Operand.read] at stores
  have words : ∀ j < 10,
      memLoad u.external (rspOf s + 104 + BitVec.ofNat 64 (8*j)) 64 =
        memLoad s.external (rspOf s + 8 + BitVec.ofNat 64
          (8*j)) 64 := by
    rcases stores with ⟨_, _, _, _, _, w9, w8, w7, w5, w6, w0, w1, w2, w3, w4⟩
    intro j hj
    rcases (by omega : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨
      j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      simp only [rspOf, Operand.read, Nat.reduceMul, BitVec.ofNat_eq_ofNat, BitVec.add_assoc,
        BitVec.reduceAdd, BitVec.add_zero]
    · exact w0
    · exact w1
    · exact w2
    · exact w3
    · exact w4
    · exact w5
    · exact w6
    · exact w7
    · exact w8
    · exact w9
  intro i hi
  have allocated {t : RamState} {p : BitVec 64} (readable : MemReadable t p 80) :
      ∀ j < 64 / 8, (t.external[p + BitVec.ofNat 64 (8 * (i / 8)) + BitVec.ofNat 64 j]?).isSome := by
    intro j hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact readable.mem _ (by omega)
  have target := Bytes.of_memLoad (n := 64) (allocated destination) (i%8) (by omega)
  have original := Bytes.of_memLoad (n := 64) (allocated source) (i%8) (by omega)
  rw [words (i / 8) (by omega)] at target
  have transferred := target.trans original.symm
  have offset (p : BitVec 64) : p + BitVec.ofNat 64 (8*(i/8)) + BitVec.ofNat 64 (i%8) =
      p + BitVec.ofNat 64 i := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 8*(i/8) + i%8 = i by omega]
  rwa [offset, offset] at transferred

end Hkdf.Proofs.ExpandFromPrk.Pack
