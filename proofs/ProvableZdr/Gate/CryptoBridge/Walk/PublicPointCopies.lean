import ProvableZdr.Gate.CryptoBridge.Walk.PublicPointRegisters
import ProvableZdr.Gate.CryptoBridge.Walk.CopyRepeat
import P256.Proofs.Projective.Multiply.Machine.Basepoint.TableSteps.Copy

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open P256.Proofs.Projective.Multiply.Machine.Basepoint.Table
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Spec P256.Proofs.Program P256.Proofs.Program.ScalarFrame
open P256.Proofs.Projective.Multiply.Machine.Basepoint
attribute [local instance] bodyBindings

/-- REP MOVSQ rows in the caller that constructs the eight projective points. -/
theorem tableCopyRow {offset : Nat} (member : offset ∈ tableCopyOffsets) :
    CopyRepeat.CopyRepeatRow table .words (P256.Spec.Program.Extracted.textAddress + BitVec.ofNat 64 offset) := by
  simp only [tableCopyOffsets, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact ⟨_, rfl, rfl, rfl, rfl⟩

/-- The copy reads either the 96 measured generator bytes or a point in the
nested frame. Each of its twelve stores remains inside that same frame. -/
theorem publicPointCopy {w : Wrapper} (image : (operation w).2.image = .p256) {args : (operation w).1}
    {h e ret state initial f g n m tick s t off dest live}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (path : Advances (returnBoundary initial) tick initial t)
    (pre : CalleePre s (returnBoundary initial) 0x10e6f0 32 65 3352)
    (inside : ∀ a, (Stack.region s 3352).Contains a → p256Owned w e a)
    (member : off ∈ tableCopyOffsets) (codeBound : off + 3 < 118431)
    (ip : t.RIP = P256.Spec.Program.Extracted.textAddress + BitVec.ofNat 64 off)
    (atPC : P256At image v tick (P256.Spec.Program.Extracted.textAddress + BitVec.ofNat 64 off) live)
    (loop : P256.Proofs.Common.Instructions.RepMovsqAny.ReadyRepLoop 0x48 t 12)
    (fromBytes : PointCopySource s t) (dst : t.regValue .rdi = stackPtr s - BitVec.ofNat 64 dest)
    (below : dest ≤ 3352) (above : 96 ≤ dest + 8) :
    P256At image v (tick + 12) (P256.Spec.Program.Extracted.textAddress + BitVec.ofNat 64 off + 3) live := by
  have loaded : P256.Spec.Program.Routines.ProgramLoaded initial := by
    have saved := keyLoadedAtEntry valid
    cases w <;> first | exact saved | contradiction
  have later : P256.Spec.Program.Extracted.textAddress + BitVec.ofNat 64 off + 3 =
      P256.Spec.Program.Extracted.textAddress + BitVec.ofNat 64 (off+3) := by
    rw [BitVec.ofNat_add, BitVec.add_assoc]
    rfl
  have nextProgram : P256.Spec.Program.Routines.InProgram
      (P256.Spec.Program.Extracted.textAddress + BitVec.ofNat 64 off + 3) := by
    rw [later]
    exact inProgram_of_textOffset _ codeBound
  apply CopyRepeat.copyPhasePrefix (p256Key image) v rc ep call machine valid fp src .words
    (forWrapper image (fun b => CopyRepeat.CopyRepeatRow b .words _) (tableCopyRow member)) atPC path ip
    loop.counter (fun _ => loop) (boundary_ne_program pre.outerBoundary (inProgram_of_textOffset off (by omega)))
    (boundary_ne_program pre.outerBoundary nextProgram)
  · intro j hj
    change j < 96 at hj
    change v.watch (t.regValue .rsi + BitVec.ofNat 64 j)
    cases fromBytes with
    | generator addr =>
      rw [addr]
      obtain ⟨val, measured⟩ := generator_byte_inProgram hj
      have hidx : (BitVec.ofNat 64 j).toNat = j := Nat.mod_eq_of_lt (by omega)
      have small : ((0x202ac8 : BitVec 64) + BitVec.ofNat 64 j).toNat = 0x202ac8+j := by
        rw [BitVec.toNat_add_of_lt (by rw [hidx]; change 0x202ac8 + j < 2^64; omega), hidx]
        rfl
      apply fp.ram _ (by rw [small]; omega) (Or.inr (by rw [small]; omega))
      rw [loaded _ _ measured]
      rfl
    | stack offset lo hi addr =>
      rw [addr]
      have low := (stack_sub_readable pre.stack (offset := offset) (len := 96) lo hi).low
      have hidx : (BitVec.ofNat 64 j).toNat = j := Nat.mod_eq_of_lt (by omega)
      apply ScalarStore.watchFootprint fp src (keyResidentAtEntry w v rc ep call fp)
      · rw [BitVec.toNat_add_of_lt (by rw [hidx]; omega), hidx]
        omega
      · exact inside _ (stack_contains pre lo hi ⟨j,hj,rfl⟩)
  · intro j hj
    change p256Owned w e (t.regValue .rdi + BitVec.ofNat 64 j).toNat
    rw [dst]
    exact inside _ (stack_contains pre below above ⟨j,hj,rfl⟩)

end ProvableZdr.Gate.CryptoBridge.P256Body
