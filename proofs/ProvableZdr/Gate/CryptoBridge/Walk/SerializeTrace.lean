import P256.Proofs.SecretKeyWrapper.Epilogue.Success.Serialize
import ProvableZdr.Gate.CryptoBridge.Walk.BlockRegistration
import X86Proofs.Lift.Lockstep

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open X86 X86.Machine X86.UserProcess X86Proofs
open P256.Proofs.SecretKeyWrapper.Epilogue.Success P256.Spec.Program P256.Spec.Program.Routines
attribute [local instance] bodyBindings

theorem serialize_registered : _root_.Crypto.BlockRow.Checked table.guardedRamWrites? serializeRows := by
  check_block_rows serializeRows

/-- The eight instructions of secret-key serialization can write only the
four payload words after the caller's eight-byte header. -/
theorem serialize_trace {b : ReturnBoundary} (outside : ¬ InProgram b.rip) {s : RamState}
    (ready : ReadyToStep s) (code : CodeIn (codeRange 0x101c29 serializeBytes) s) (pre : SerializePre s) :
    ∃ t, Advances b 8 s t ∧ (serializeEffect s).Holds s t ∧
      _root_.Crypto.StoreTrace table.guardedRamWrites? b s 8 ((Component.mem (s.regValue .rbx + 8) 32).Covers) := by
  obtain ⟨t, run, _, _, held, trace⟩ := serialize_checked b outside _ serialize_registered s ready code pre
  refine ⟨t, run, held, trace.mono ?_⟩
  have base : (Operand.reg 3 : Operand 64).read s = s.regValue .rbx := by rfl
  rintro a ⟨w, written, hit⟩
  simp only [serializeEffect, List.mem_cons, List.not_mem_nil, or_false] at written
  rcases written with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [Write.component_reg, Write.component_mem, Nat.reduceDiv] at hit
  all_goals try exact hit.elim
  all_goals rw [base] at hit
  · exact memWordWithin (off := 0) (width := 8) (by decide) (by simpa using hit)
  · exact memWordWithin (off := 8) (width := 8) (by decide) (by simpa [BitVec.add_assoc] using hit)
  · exact memWordWithin (off := 16) (width := 8) (by decide) (by simpa [BitVec.add_assoc] using hit)
  · exact memWordWithin (off := 24) (width := 8) (by decide) (by simpa [BitVec.add_assoc] using hit)

end ProvableZdr.Gate.CryptoBridge.P256Body
