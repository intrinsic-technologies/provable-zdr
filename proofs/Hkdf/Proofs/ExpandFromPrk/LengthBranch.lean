import Crypto.MarkedBlock
import Crypto.Compat.Frame
import Crypto.Compat.Ram
import Hkdf.Proofs.Common.Machine.Code
import X86Proofs.Instructions.Mov.Triple
import X86Proofs.Instructions.Branch.Triple
import X86Proofs.Instructions.Cmp.Generated.Imm8.Triple

namespace Hkdf.Proofs.ExpandFromPrk

open Hkdf.Spec.Program Hkdf.Proofs.Common.Machine
open Prelude X86 X86.Machine X86.UserProcess X86Proofs

def dispatchPCs : List (BitVec 64) := [0x20001231, 0x20001234, 0x20001237, 0x2000123c, 0x20001240]

/-- The expand wrapper branches to its rejection epilogue exactly when RSI is
shorter than SHA-256's 32-byte minimum PRK. Both instructions preserve RAM
and the status value set in EAX immediately before this comparison. -/
theorem prk_length_branch_traced [Bindings] {s : RamState} {boundary : ReturnBoundary}
    (ready : ReadyToStep s) (loaded : ProgramLoaded s) (pc : s.RIP = 0x2000123c)
    (outside : ¬ InProgram boundary.rip) :
    ∃ t, Advances boundary 2 s t ∧ _root_.Crypto.SiteTrace boundary s 2 dispatchPCs ∧ ReadyToStep t ∧
      t.RIP = (if (s.regValue .rsi).toNat < 32 then 0x20001406 else 0x20001246) ∧
      AgreesExcept [.flags, .rip] s t := by
  have code := programLoaded_codeIn loaded
  obtain ⟨u, cmpRun, readyU, cmp⟩ :=
    (cmp_r64_imm8_effect_step 0x2000123c 0x48 0xfe 0x20 (by simp [RexWPrefix]) rfl rfl).advances
      ready (programText_slice code 0x123c [0x48,0x83,0xfe,0x20] (by decide) (by decide +kernel)) pc
      (boundary_ne_program outside (inProgram_of_textOffset 0x1240 (by decide)))
  have frame : AgreesExcept [.flags, .rip] s u := cmp.agrees
  have carry : (StatusFlags.ofRFLAGS u.RFLAGS).CF = decide ((s.regValue .rsi).toNat < 32) :=
    cmp.flags.1
  obtain ⟨t, step, readyT, branch⟩ := jcc_rel32_effect_step 0x20001240 2 0x1c0 u readyU
    (programText_slice (frame.codeIn (by simp [Component.Covers]) code)
      0x1240 [0x0f,0x82,0xc0,0x01,0,0] (by decide) (by decide +kernel))
    ⟨cmp.rip, fun _ => by crypto_decide_ram⟩
  have target := branch.rip
  change t.RIP = (if (StatusFlags.ofRFLAGS u.RFLAGS).CF then 0x20001406 else 0x20001246) at target
  simp only [carry, decide_eq_true_eq] at target
  have run : Advances boundary 1 u t := Advances.of_step step (.inl (by
    rw [target]
    split
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x1406 (by decide))
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x1246 (by decide))))
  have jumpFrame : AgreesExcept [.rip] u t := branch.agrees
  have ip : u.RIP = 0x20001240 := cmp.rip
  have one : _root_.Crypto.SiteTrace boundary s 1 dispatchPCs := .one (pc ▸ (by decide : (0x2000123c : BitVec 64) ∈ dispatchPCs))
  have two : _root_.Crypto.SiteTrace boundary u 1 dispatchPCs := .one (ip ▸ (by decide : (0x20001240 : BitVec 64) ∈ dispatchPCs))
  exact ⟨t, cmpRun.trans run, one.append cmpRun two, readyT, target, (frame.trans jumpFrame).mono (by simp)⟩

/-- Execute the status initialization together with the length test. The
epilogue receives status 1 on every short PRK, regardless of the other inputs. -/
theorem prk_status_and_length_branch_traced [Bindings] {s : RamState} {boundary : ReturnBoundary}
    (ready : ReadyToStep s) (loaded : ProgramLoaded s) (pc : s.RIP = 0x20001237)
    (outside : ¬ InProgram boundary.rip) :
    ∃ t, Advances boundary 3 s t ∧ _root_.Crypto.SiteTrace boundary s 3 dispatchPCs ∧ ReadyToStep t ∧ t.regValue .rax = 1 ∧
      t.RIP = (if (s.regValue .rsi).toNat < 32 then 0x20001406 else 0x20001246) ∧
      AgreesExcept [.reg 0, .flags, .rip] s t := by
  obtain ⟨u, run, readyU, mov⟩ := (mov_r32_imm32_effect_step 0x20001237 0xb8 (by decide) 1).advances
    ready (programText_slice (programLoaded_codeIn loaded) 0x1237 [0xb8,1,0,0,0]
      (by decide) (by decide +kernel)) pc
    (boundary_ne_program outside (inProgram_of_textOffset 0x123c (by decide)))
  have frame : AgreesExcept [.reg 0, .rip] s u := mov.agrees
  have loadedU : ProgramLoaded u := fun a b inside =>
    (Crypto.Compat.ram_byte_unchanged frame a (by simp [Component.Covers])).trans (loaded a b inside)
  obtain ⟨t, guard, tail, finalReady, target, preserved⟩ :=
    prk_length_branch_traced readyU loadedU mov.rip outside
  have status : u.regValue .rax = 1 := mov.writes
  have retStatus : t.regValue .rax = u.regValue .rax := preserved.read (n := 64) (r := 0) (by simp)
  have len : u.regValue .rsi = s.regValue .rsi := frame.read (n := 64) (r := 6) (by simp)
  have one : _root_.Crypto.SiteTrace boundary s 1 dispatchPCs := .one (pc ▸ (by decide : (0x20001237 : BitVec 64) ∈ dispatchPCs))
  exact ⟨t, run.trans guard, one.append run tail, finalReady, retStatus.trans status, len ▸ target,
    (frame.trans preserved).mono (by simp)⟩

end Hkdf.Proofs.ExpandFromPrk
