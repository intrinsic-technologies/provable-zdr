import P256.Proofs.SecretKeyWrapper.Entry
import ProvableZdr.Gate.CryptoBridge.Walk.BlockSites
import ProvableZdr.Gate.CryptoBridge.Walk.BlockRegistration
import X86Proofs.Lift.Lockstep
import ProvableZdr.Gate.Proof.Crypto.Certified

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open X86 X86.Machine X86.UserProcess X86Proofs
open P256.Spec P256.Spec.Program P256.Spec.Program.Routines P256.Proofs.Program P256.Proofs.SecretKeyWrapper
attribute [local instance] bodyBindings

theorem secretInputRows : _root_.Crypto.BlockRow.Checked table.guardedRamWrites? Copy.runRows := by
  check_block_rows Copy.runRows

private theorem input_effect {s : RamState} {a : BitVec 64} (written : _root_.Crypto.WritesByte (Copy.effect s).writes a) :
    (Component.mem (stackPtr s + 72) 32).Covers a := by
  obtain ⟨w, member, hit⟩ := written
  simp only [Copy.effect, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [Write.component_reg, Write.component_mem, Nat.reduceDiv] at hit
  all_goals try exact hit.elim
  all_goals first
    | exact memWordWithin (off := 2) (width := 1) (by decide) hit
    | exact memWordWithin (off := 0) (width := 2) (by decide) hit
    | exact memWordWithin (off := 7) (width := 8) (by decide) hit
    | exact memWordWithin (off := 15) (width := 8) (by decide) hit
    | exact memWordWithin (off := 23) (width := 8) (by decide) hit
    | exact memWordWithin (off := 31) (width := 1) (by decide) hit
    | exact memWordWithin (off := 3) (width := 4) (by decide) hit

/-- Every valid secret-key invocation reaches the fourteen input-copy instructions.
Their seven stores touch only the 32 bytes starting 144 bytes below the original RSP. -/
theorem secret_input_at_23 {initial : RamState} {input : ByteArray}
    (machine : Proof.Crypto.MachineReady initial) (valid : Proof.Crypto.secretOp.valid initial input) :
    ∃ s, Advances (returnBoundary initial) 23 initial s ∧ GuardedEntry initial s input ∧
      _root_.Crypto.StoreTrace (_root_.Crypto.BlockRow.restrict Copy.runRows table.guardedRamWrites?) (returnBoundary initial) s 14
        ((Component.mem (stackPtr initial - 144) 32).Covers) := by
  obtain ⟨slices, call⟩ := valid
  obtain ⟨s, prior, entry⟩ := guards_exact machine.1 machine.2 call
  obtain ⟨_, _, _, _, _, trace⟩ := Copy.run_checked _ (outer_boundary call machine.2 machine.1) input _ secretInputRows.restrict
    s entry.ready (programText_slice (programLoaded_codeIn entry.loaded) 0x1a60 Copy.bytes (by decide) (by decide +kernel))
    (guarded_copy_pre call entry)
  refine ⟨s, prior, entry, trace.mono ?_⟩
  have addr : stackPtr s + 72 = stackPtr initial - 144 := by
    rw [entry.rsp]; simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  exact fun a hit => addr ▸ input_effect hit

end ProvableZdr.Gate.CryptoBridge.P256Body
