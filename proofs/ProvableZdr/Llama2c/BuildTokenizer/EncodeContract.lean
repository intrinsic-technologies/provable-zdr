import ProvableZdr.Llama2c.BuildTokenizer.EncodeWalk

namespace ProvableZdr.Llama2c.BuildTokenizer.Encode
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng Img.Fn.encode

noncomputable def mallocCost (n : Nat) := 10+(callsBudget Img.image "malloc" Build.allocSpec 0+(n+1))
noncomputable def scratchCost := mallocCost (6+seedCost)
def installCost := 224000+(5+(3+sortCost+1))+1
noncomputable def indexCost := mallocCost (16+(installCost+scratchCost+1))
noncomputable def cost := 40+(indexCost+scratchCost)

end ProvableZdr.Llama2c.BuildTokenizer.Encode
