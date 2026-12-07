import ProvableZdr.Llama2c.MapWeights.Layout
import X86Proofs.Program.ImageSections

namespace ProvableZdr.Llama2c.MapWeights.Allocation
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Compute.Forward

/-- The concrete instructions needed by a null-destination certificate.
    Descriptor stores are MOV m64,r64, and the embedding uses indexed MOVSS. -/
def storeBytes : Allocation → List UInt8
  | .descriptor .tokens => [0x48,0x89,0x18]
  | .embedding => [0xf3,0x0f,0x11,0x04,0x8f]
  | .descriptor .key => [0x48,0x89,0x3a]
  | .descriptor .attentionOut => [0x48,0x89,0x10]
  | .descriptor .classifier => [0x4c,0x89,0x30]
  | _ => [0x48,0x89,0x0a]

theorem linkedStore (a : Allocation) : ∀ b∈codeRange a.faultPC a.storeBytes, b∈Img.image.code := by
  let addr := a.faultPC.toNat-0x401000
  apply codeRange_sub_section (s:=Img.load1Section) (sections:=Img.sections) (by exact List.mem_cons_self)
    addr a.storeBytes.length
  all_goals cases a with
    | embedding => decide +kernel
    | descriptor f => cases f <;> decide +kernel

end ProvableZdr.Llama2c.MapWeights.Allocation
