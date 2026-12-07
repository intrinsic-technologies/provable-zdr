import P256.Proofs.ReadBe.Entry.Capacity
import P256.Proofs.ReadBe.Entry.Prologue
import ProvableZdr.Gate.CryptoBridge.BodyRule

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open X86 X86.Machine X86.UserProcess X86Proofs
open Prelude P256.Proofs.Program P256.Spec.Program.Routines
attribute [local instance] bodyBindings

/-- The scalar size and limb count fix the first branch of ReadBe for every caller. -/
theorem readBeCapacityCheckpoint {b boundary} (pre : P256.Proofs.ReadBe.Pre b boundary) :
    ∃ t, Advances boundary 13 b t ∧ t.RIP = 0x1190b1 ∧ stackPtr t = P256.Proofs.ReadBe.frameBase b ∧
      t.regValue .r14 = b.regValue .rdx ∧ ReadyToStep t ∧ ProgramLoaded t := by
  obtain ⟨u, seven, ready, loaded, ip, sp, _, saved⟩ := P256.Proofs.ReadBe.Entry.prologue_correct pre
  have limbs : u.regValue .rcx = 4 := (saved.read (n := 64) (r := 1)
    (by simp [P256.Proofs.ReadBe.Entry.prologueComponents, P256.Proofs.Program.saveFrame])).trans pre.limbs
  have bits : u.regValue .r8 = 256 := (saved.read (n := 64) (r := 8)
    (by simp [P256.Proofs.ReadBe.Entry.prologueComponents, P256.Proofs.Program.saveFrame])).trans pre.bits
  obtain ⟨t, six, rt, pc, output, rest⟩ := P256.Proofs.ReadBe.Entry.capacity_correct ready loaded ip limbs bits pre.outerBoundary
  refine ⟨t, seven.trans six, pc, ?_, ?_, rt, ?_⟩
  · have unchanged : stackPtr t = stackPtr u := rest.read (n := 64) (r := 4) (by simp)
    exact unchanged.trans sp
  · exact output.trans ((saved.read (n := 64) (r := 2)
      (by simp [P256.Proofs.ReadBe.Entry.prologueComponents, P256.Proofs.Program.saveFrame])))
  · have mem := rest.external (by simp [Component.Covers])
    intro a b ha
    rw [mem]
    exact loaded a b ha

/-- The next MOV leaves the callee's frame base in RSP immediately before
the eight-byte limb-count store. -/
theorem readBeStoreCheckpoint {b boundary} (pre : P256.Proofs.ReadBe.Pre b boundary) :
    ∃ t, Advances boundary 14 b t ∧ stackPtr t = P256.Proofs.ReadBe.frameBase b := by
  obtain ⟨s, prior, ip, sp, _, ready, loaded⟩ := readBeCapacityCheckpoint pre
  obtain ⟨t, one, _, held⟩ :=
    (mov_r32_r32_rex_effect_step 0x1190b1 0x44 0xc3 (by simp [RexNoWPrefix]) rfl).advances ready
      (programText_slice (programLoaded_codeIn loaded) 0x190b1 _ (by decide +kernel) (by decide +kernel)) ip
      (boundary_ne_program pre.outerBoundary (inProgram_of_textOffset 0x190b4 (by decide)))
  change (movR32R32Effect 0x1190b1 3 3 8 s).Holds s t at held
  have same : AgreesExcept [.reg 3,.rip] s t := held.agrees
  exact ⟨t,prior.trans one,(same.read (n := 64) (r := 4) (by simp)).trans sp⟩

end ProvableZdr.Gate.CryptoBridge.P256Body
