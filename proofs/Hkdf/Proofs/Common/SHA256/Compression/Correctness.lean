import Hkdf.Proofs.Common.SHA256.Compression.Assembly
import Hkdf.Proofs.Common.SHA256.Compression.Values.Complete

set_option autoImplicit false

namespace Hkdf.Proofs.Common.SHA256.Compression

open X86 X86.Machine X86.UserProcess X86Proofs Hkdf.Spec.Program

/-- The complete compression block consumes exactly one raw tick per decoded row. -/
theorem block_correct_exact [Bindings] {initial : RamState} {boundary hash block}
    (ready : ReadyToStep initial) (loaded : ProgramLoaded initial)
    (outside : ¬ InProgram boundary.rip) (pre : BlockPre initial hash block) :
    ∃ final, Advances boundary Decoded.instructions.length initial final ∧
      BlockResult initial final boundary hash block :=
  block_result_of_values_exact ready loaded outside pre
    (Values.Correctness.hashState_correct pre.registers pre.inputBytes)

theorem block_correct [Bindings] : BlockCorrect := by
  intro initial boundary hash block ready loaded outside pre
  obtain ⟨final, _, result⟩ := block_correct_exact ready loaded outside pre
  exact ⟨final, result⟩

end Hkdf.Proofs.Common.SHA256.Compression
