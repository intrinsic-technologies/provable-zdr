import P256.Proofs.Program.Push
import P256.Proofs.Program.Interface
import X86Proofs.Instructions.Sub.Generated.Imm32.Triple
import X86Proofs.Instructions.Mov.Triple
import X86Proofs.Instructions.Cmp.Generated.Imm8.Triple
import X86Proofs.Instructions.Branch.Triple

set_option autoImplicit false

open P256.Proofs.Program (CalleePre boundary_ne_program inProgram_of_textOffset programLoaded_codeIn programText_slice readyToStep)

namespace P256.Proofs.SignatureFromDer.Decode

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines Prelude X86 X86.Machine X86.UserProcess X86Proofs

def savedMemory (s : RamState) : Ram :=
  memStore (memStore (memStore s.external (stackPtr s - 8) (s.regValue .r15))
    (stackPtr s - 16) (s.regValue .r14)) (stackPtr s - 24) (s.regValue .rbx)

end P256.Proofs.SignatureFromDer.Decode
