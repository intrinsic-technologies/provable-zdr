import ProvableZdr.Mallocng.ScratchDepth.Interior.Observe.Walk
import ProvableZdr.Mallocng.ScratchDepth.Interior.ProtectInterior

namespace ProvableZdr.Mallocng.ScratchDepth.Interior.Observe
open X86Proofs.VM LinuxUser LinuxUserProofs.VM ProvableZdr.Llama2c.Composition ProvableZdr.Llama2c.Composition.CallLegs ProvableZdr.Llama2c.Img

/-- The three per-invocation guarantees used by the allocator rows. -/
structure Facts (l : Launch) (entry : List Decision) (start : State image) (stack : List (Frame KernelData)) : Prop where
  stackBound : AllocatorStackBound l instrs entry start stack
  protectAnon : AllocatorMprotectAnon l entry start stack
  observed : InteriorObserved l entry start stack

end ProvableZdr.Mallocng.ScratchDepth.Interior.Observe
