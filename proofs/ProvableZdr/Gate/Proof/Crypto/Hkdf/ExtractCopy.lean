import Hkdf.Proofs.Standard.Extract.Copy
import ProvableZdr.Gate.CryptoBridge.Walk.BlockRegistration
import ProvableZdr.Gate.CryptoBridge.Walk.BlockSites
import ProvableZdr.Gate.CryptoBridge.Body.Hkdf

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows
open Hkdf.Spec.Program Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge
open Hkdf.Proofs.Common.Machine Hkdf.Proofs.Common.Field Hkdf.Proofs.Standard.Extract.Copy
open Hkdf.Proofs.Key.Tail.Copy (external_write_reg external_write_mem)
attribute [local instance] bodyBindings

theorem extractCopyRegistered : _root_.Crypto.BlockRow.Checked HkdfBody.table.guardedRamWrites? runRows := by
  check_block_rows runRows

/-- All eight stores in the measured return copy fall in its 32-byte output
or the four temporary stack words, under their original block precondition. -/
theorem extractCopySiteTrace {b : ReturnBoundary} (outside : ¬ InProgram b.rip) {s : RamState}
    (ready : ReadyToStep s) (loaded : ProgramLoaded s) (pre : Pre s) :
    ∃ t, Advances b 13 s t ∧ (effect s).Holds s t ∧
      _root_.Crypto.StoreTrace (_root_.Crypto.BlockRow.restrict runRows HkdfBody.table.guardedRamWrites?) b s 13
        (fun a => (Component.mem (rspOf s + 16) 32).Covers a ∨ (Component.mem (outputPtr s) 32).Covers a) := by
  obtain ⟨t, run, _, _, held, trace⟩ := run_checked b outside _ extractCopyRegistered.restrict s ready (code loaded) pre
  refine ⟨t, run, held, trace.mono ?_⟩
  rintro a ⟨w, member, hit⟩
  simp only [effect, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [Write.component_reg, Write.component_mem, Nat.reduceDiv] at hit
  all_goals try exact hit.elim
  · exact .inl (memWordWithin (off := 24) (width := 8) (by decide) (by simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_assoc, BitVec.reduceAdd] using hit))
  · exact .inl (memWordWithin (off := 16) (width := 8) (by decide) (by simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_assoc, BitVec.reduceAdd] using hit))
  · exact .inl (memWordWithin (off := 8) (width := 8) (by decide) (by simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_assoc, BitVec.reduceAdd] using hit))
  · exact .inl (memWordWithin (off := 0) (width := 8) (by decide) (by simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_assoc, BitVec.reduceAdd] using hit))
  · exact .inr (memWordWithin (off := 24) (width := 8) (by decide) (by simpa using hit))
  · exact .inr (memWordWithin (off := 16) (width := 8) (by decide) (by simpa using hit))
  · exact .inr (memWordWithin (off := 8) (width := 8) (by decide) (by simpa using hit))
  · exact .inr (memWordWithin (off := 0) (width := 8) (by decide) (by simpa using hit))

end ProvableZdr.Gate.Proof.Crypto.HkdfRows
