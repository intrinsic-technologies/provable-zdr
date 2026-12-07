import Hkdf.Proofs.Common.Machine.Code
import X86Proofs.Instructions.Add.Generated.RR.Triple
import X86Proofs.Instructions.Movzx.Generated.RR8.Triple

namespace Hkdf.Proofs.ExpandFromPrk

open Hkdf.Spec.Program Hkdf.Proofs.Common.Machine
open Prelude X86 X86.Machine X86.UserProcess X86Proofs

/-- Translate the expansion body's AL result into the exported status. The
successful return stays zero and the output-length rejection becomes two. -/
theorem expandStatus [Bindings] {s : RamState} {boundary : ReturnBoundary}
    (ready : ReadyToStep s) (loaded : ProgramLoaded s) (pc : s.RIP = 0x20001401)
    (outside : ¬ InProgram boundary.rip) :
    ∃ t, Advances boundary 2 s t ∧ ReadyToStep t ∧ t.RIP = 0x20001406 ∧
      (t.regValue .rax).setWidth 32 =
        ((s.regValue .rax).setWidth 8).setWidth 32 + ((s.regValue .rax).setWidth 8).setWidth 32 ∧
      AgreesExcept [.reg 0, .flags, .rip] s t := by
  have code := programLoaded_codeIn loaded
  obtain ⟨u, first, ru, mov⟩ := (movzx_r32_r8_norex_effect_step 0x20001401 0xc0 rfl).advances
    ready (programText_slice code 0x1401 [0x0f,0xb6,0xc0] (by decide) (by decide +kernel)) pc
    (boundary_ne_program outside (inProgram_of_textOffset 0x1404 (by decide)))
  have kept : AgreesExcept [.reg 0,.rip] s u := mov.agrees
  obtain ⟨t, second, rt, add⟩ := (add_r32_r32_effect_step 0x20001404 0xc0 rfl).advances
    ru (programText_slice (kept.codeIn (by simp [Component.Covers]) code) 0x1404 [0x01,0xc0]
      (by decide) (by decide +kernel)) mov.rip
    (boundary_ne_program outside (inProgram_of_textOffset 0x1406 (by decide)))
  have ext : u.regValue .rax = (((s.regValue .rax).setWidth 8).setWidth 32).setWidth 64 := mov.writes
  have sum : t.regValue .rax = (((u.regValue .rax).setWidth 32) + (u.regValue .rax).setWidth 32).setWidth 64 :=
    add.writes
  have changed : AgreesExcept [.reg 0,.flags,.rip] u t := add.agrees
  exact ⟨t,first.trans second,rt,add.rip,by rw [sum, ext]; simp,
    (kept.trans changed).mono (by simp)⟩

end Hkdf.Proofs.ExpandFromPrk
