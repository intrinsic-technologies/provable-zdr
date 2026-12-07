import ProvableZdr.Gate.CryptoBridge.SaveSites

namespace ProvableZdr.Gate.CryptoBridge

open X86 X86Proofs LinuxUser LinuxUserProofs

private instance (b : UInt8) : Decidable (RexPrefix b.toBitVec) := by
  unfold RexPrefix
  infer_instance

/-- The PUSH opcode and its optional REX byte determine the saved register. -/
def Save.decode? : List UInt8 → Option Save
  | [op] => if h : PushOpcode op then some (.short op h) else none
  | [b, op] => if h : RexPrefix b.toBitVec ∧ PushOpcode op then some (.rex b op h.1 h.2) else none
  | _ => none

@[simp] theorem Save.decode_bytes (x : Save) : Save.decode? x.bytes = some x := by
  cases x with
  | short op ok => simp [Save.bytes, Save.decode?, ok]
  | rex b op hb ho => simp [Save.bytes, Save.decode?, hb, ho]

/-- Look up the marked instruction in the frozen release. -/
def Text.instruction? (im : Text) (pc : Nat) : Option (List UInt8) := do
  guard (im.base ≤ pc)
  let off := pc - im.base
  guard (off < im.lengths.size)
  let n := (im.lengths.getD off).toNat
  guard (n ≠ 0)
  return im.bytes off n

theorem Text.Site.instruction {im pc bs} (h : Text.Site im pc bs) :
    im.instruction? pc = some bs := by
  obtain ⟨off, bound, rfl, marked, rfl⟩ := h
  simp [Text.instruction?, bound, marked, guard]

end ProvableZdr.Gate.CryptoBridge
