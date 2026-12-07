import Crypto.Compat.Ram
import Hkdf.Proofs.Common.SHA256.State
import X86Proofs.Instructions.Test.Generated.RR.Triple
import X86Proofs.Instructions.Branch.Triple

set_option autoImplicit false

namespace Hkdf.Proofs.Common.SHA256

open Hkdf.Spec Hkdf.Spec.Program Prelude X86 X86.Machine X86.UserProcess X86Proofs
open Hkdf.Proofs.Common.Machine

theorem entry_branch_observed [Bindings] {s : RamState} {boundary : ReturnBoundary}
    {hash : Array UInt32} {input : ByteArray} {count : Nat}
    (pre : CompressionPre s boundary hash input count) :
    ∃ u t, Advances boundary 1 s u ∧ ReadyToStep u ∧ u.RIP = 0x200095c3 ∧
      Advances boundary 1 u t ∧ ReadyToStep t ∧
      t.RIP = (if count = 0 then 0x2000bdd8 else 0x200095c9) ∧
      AgreesExcept [.flags, .rip] s t := by
  have hbound : count < 2^64 := by
    have hb := pre.inputBounded
    change (s.regValue .rsi).toNat + 64 * count < 2^32 at hb
    omega
  have hz : (s.regValue .rdx = 0) ↔ count = 0 := by
    rw [pre.countRegister]
    constructor
    · intro h
      have hn := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbound] at hn
      exact hn
    · rintro rfl
      rfl
  obtain ⟨u, hu, hru, heu⟩ :=
    (test_r64_r64_effect_step 0x200095c0 0x48 0xd2 (by constructor <;> rfl) rfl).advances
      (supportedMachine_readyToStep pre.machine)
      (programText_slice (programLoaded_codeIn pre.loaded) 0x95c0
        [0x48,0x85,0xd2] (by decide +kernel) (by decide +kernel)) pre.rip
      (boundary_ne_program pre.outerBoundary (inProgram_of_textOffset 0x95c3 (by decide +kernel)))
  have hfu : AgreesExcept [.flags,.rip] s u := heu.agrees
  have zf : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (s.regValue .rdx == 0) := by
    have h := heu.flags.2.2.2.1
    change (StatusFlags.ofRFLAGS u.RFLAGS).ZF = ((s.regValue .rdx &&& s.regValue .rdx) == 0) at h
    simpa only [BitVec.and_self] using h
  obtain ⟨t, step, hrt, het⟩ := jcc_rel32_effect_step 0x200095c3 4 0x280f u hru
    (programText_slice (hfu.codeIn (by simp [Component.Covers]) (programLoaded_codeIn pre.loaded))
      0x95c3 [0x0f,0x84,0x0f,0x28,0,0] (by decide +kernel) (by decide +kernel))
    ⟨heu.rip, fun _ => by crypto_decide_ram⟩
  have ht : t.RIP = (if count = 0 then 0x2000bdd8 else 0x200095c9) := by
    rw [het.rip]
    change (if (StatusFlags.ofRFLAGS u.RFLAGS).ZF then (0x2000bdd8 : BitVec 64) else 0x200095c9) = _
    rw [zf]
    simp only [beq_iff_eq, hz]
  have ha : Advances boundary 1 u t := Advances.of_step step (.inl (by
    rw [ht]
    split
    · exact boundary_ne_program pre.outerBoundary (inProgram_of_textOffset 0xbdd8 (by decide +kernel))
    · exact boundary_ne_program pre.outerBoundary (inProgram_of_textOffset 0x95c9 (by decide +kernel))))
  have hft : AgreesExcept [.rip] u t := het.agrees
  exact ⟨u, t, hu, hru, heu.rip, ha, hrt, ht, (hfu.trans hft).mono (by simp)⟩

theorem entry_branch [Bindings] {s : RamState} {boundary : ReturnBoundary}
    {hash : Array UInt32} {input : ByteArray} {count : Nat}
    (pre : CompressionPre s boundary hash input count) :
    ∃ t, Advances boundary 2 s t ∧ ReadyToStep t ∧
      t.RIP = (if count = 0 then 0x2000bdd8 else 0x200095c9) ∧
      AgreesExcept [.flags, .rip] s t := by
  obtain ⟨_, t, test, _, _, branch, ready, target, frame⟩ := entry_branch_observed pre
  exact ⟨t, test.trans branch, ready, target, frame⟩

end Hkdf.Proofs.Common.SHA256
