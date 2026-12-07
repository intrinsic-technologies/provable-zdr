import ProvableZdr.Llama2c.BuildTokenizer.EncodeReturn
import ProvableZdr.Llama2c.BuildTokenizer.EncodeBody
import ProvableZdr.Llama2c.BuildTokenizer.EncodeStart
import ProvableZdr.Llama2c.BuildTokenizer.EncodeIndexReturn
import ProvableZdr.Llama2c.BuildTokenizer.EncodePrologue

namespace ProvableZdr.Llama2c.BuildTokenizer.Encode
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Llama2c.ChatLoop Mallocng Musl.Stdio Img.Fn.encode

noncomputable def releaseCost := 9+callsBudget Img.image "free" releaseSpec 0
def bodyCost := 1109*1152+(6+44500000*1152)
noncomputable def seedCost := 700+bodyCost+releaseCost+11

theorem keptTask {m k W tid} (fr : KeptBytes m k W) (cur : CallsTaskEntry m tid) : CallsTaskEntry k tid := by
  obtain ⟨_,eq⟩ := fr.eq
  rw [eq]; exact cur.of_tasks rfl rfl

end ProvableZdr.Llama2c.BuildTokenizer.Encode
