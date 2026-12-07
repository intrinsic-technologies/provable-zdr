import ProvableZdr.Gate.Contracts.CallSetup.Joint
import ProvableZdr.Gate.Contracts.CallSetup.InstructionHistory

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs

/-- A concrete part of one lifted block. The offset is relative to its first
instruction in the placed function's instruction table. -/
structure BlockSpan where
  entry : VM.Entry KernelData
  block : Nat
  offset : Nat
  steps : Nat
  withinBlock : offset + steps < (entry.func.counts block).length

def BlockSpan.pc (b : BlockSpan) (j : Nat) : BitVec 64 :=
  let code := b.entry.fn.code
  b.entry.place.pc code (code.firsts.get b.block + b.offset + j)

def BlockSpan.path (b : BlockSpan) : InstructionPath := ⟨b.pc,b.steps⟩

end ProvableZdr.Gate.Proof.CallSetup
