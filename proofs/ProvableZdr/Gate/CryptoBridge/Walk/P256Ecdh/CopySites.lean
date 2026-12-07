import P256.Spec.Program.Extracted.Image

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open P256.Spec.Program

/-- Locations of REP MOVSQ in the ECDH routine's projective table construction. -/
def ecdhProjectiveCopies : List Nat :=
  [0xdb, 0x14a, 0x178, 0x191, 0x1a7, 0x1c0, 0x1ce, 0x1e4, 0x1fd, 0x20b, 0x221, 0x23a, 0x24d, 0x263, 0x27c, 0x28f, 0x2a5, 0x2be, 0x2d1, 0x2ef]

/-- All twenty table copies use the three-byte REP MOVSQ encoding in the measured text. -/
theorem ecdhProjectiveCopyEncoding {off} (site : off ∈ ecdhProjectiveCopies) :
    off+3 < 118431 ∧ Extracted.textBytes.toListFrom off 3 = [0xf3,0x48,0xa5] := by
  simp only [ecdhProjectiveCopies,List.mem_cons,List.not_mem_nil,or_false] at site
  rcases site with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact ⟨by decide,by decide +kernel⟩

/-- The eight bytes read by the tag-04 length comparison are in the measured image. -/
theorem ecdhTagFourLengthBytes (i : Fin 8) :
    Extracted.programSections.fetchByte (0x2026a0 + BitVec.ofNat 64 i.val) =
      some (if i.val=0 then 65 else 0) :=
  (show ∀ j : Fin 8, Extracted.programSections.fetchByte (0x2026a0 + BitVec.ofNat 64 j.val) =
    some (if j.val=0 then 65 else 0) by decide +kernel) i

end ProvableZdr.Gate.CryptoBridge.P256Body
