import P256.Proofs.SecretKeyWrapper.Epilogue.State
import X86Proofs.Instructions.Mov.Triple

set_option autoImplicit false

namespace P256.Proofs.SecretKeyWrapper.Epilogue

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines P256.Proofs.Program
open Prelude X86 X86.Machine X86.UserProcess X86Proofs

theorem reject_branch [Bindings] {initial t : RamState}
    (state : State initial t) (outside : ¬ InProgram (returnBoundary initial).rip)
    (rip : t.RIP = 0x101c08) :
    ∃ u, Advances (returnBoundary initial) 1 t u ∧ State initial u ∧
      u.RIP = 0x101c0d ∧ u.regValue .rax = 1 ∧ u.external = t.external := by
  obtain ⟨u,run,ready,effect⟩ := (mov_r32_imm32_effect_step 0x101c08 0xb8 (by decide) 1).advances
    (readyToStep state.machine state.bindingsSupported)
    (programText_slice (programLoaded_codeIn state.loaded) 0x1c08 _
      (by decide) (by decide +kernel)) rip
    (boundary_ne_program outside (inProgram_of_textOffset 0x1c0d (by decide)))
  have frame : AgreesExcept [.reg 0,.rip] t u := effect.agrees
  exact ⟨u,run,state.after_registers ready frame (by simp [Component.Covers])
    (by simp) (by simp),effect.rip,effect.writes,frame.external (by simp [Component.Covers])⟩

end P256.Proofs.SecretKeyWrapper.Epilogue
