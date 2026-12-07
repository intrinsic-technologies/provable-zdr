import ProvableZdr.Llama2c.CallLegs.AllocatorInterior
import ProvableZdr.Llama2c.Img.Instrs
import ProvableZdr.Mallocng.Contracts

namespace ProvableZdr.Mallocng.ScratchDepth.Interior
open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Llama2c.Composition ProvableZdr.Llama2c.Composition.CallLegs ProvableZdr.Llama2c.Img

/-- A physical property for an admitted call to an exported symbol. The entry
    identifies both the saved outer frames and the running lifted thread. The
    two environment facts exclude network delivery and external reaping. -/
def AdmittedProperty (f : Sym) (S : CallsSpec false)
    (property : Launch → List Decision → State image → List (Frame KernelData) → Prop) : Prop :=
  ∀ (l : Launch) (entry : List Decision) (start : State image) (stack : List (Frame KernelData))
    (c : S.Ctx) (args : Values Value Reg.count) (t : Thread KernelData),
    S.pre c args start.machine.external →
    Thread.enterFn image f args start.machine.external stack = some t →
    Agrees instrs.lifting start → Running start l.tid t → OnlyTask start.machine l.tid →
    0x401100 ≤ (reg start.machine .rsp).toNat →
    (∀ id, start.machine.external.socket? id = none) → NoExternalZombie start.machine.external →
    property l entry start stack

/-- The physical RSP upper bound at all interior prefixes of an admitted call. -/
def AdmittedStackBound (f : Sym) (S : CallsSpec false) : Prop :=
  AdmittedProperty f S fun l => AllocatorStackBound l instrs

end ProvableZdr.Mallocng.ScratchDepth.Interior
