import ProvableZdr.Llama2c.BuildTokenizer.BuildMainMalloc

namespace ProvableZdr.Llama2c.BuildTokenizer.Build
set_option maxRecDepth 6000
open X86 X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng Musl.Stdio Llama2c.Calls

/-- The builder return word, saved registers, object and still-live main
    locals all lie above the nested malloc scratch. -/
def mainKeep (raw : BitVec 64) (extra : List Range) : List Range := (raw-1112,1112)::extra

end ProvableZdr.Llama2c.BuildTokenizer.Build
