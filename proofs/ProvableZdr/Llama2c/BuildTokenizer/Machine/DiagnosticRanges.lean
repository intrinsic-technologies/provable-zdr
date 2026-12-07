import ProvableZdr.Llama2c.Musl.Stdio.Physical
import ProvableZdr.Mallocng.Layout

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine
open LinuxUser LinuxUserProofs Musl.Stdio

/-- Stack, stderr and errno cover the short diagnostic's user stores. For
the formatted diagnostic the same ranges protect global words below the stack. -/
def diagnosticWrites (sp : Ptr) : List Range :=
  [(sp-2216,2216),(stderr,Musl.Stdio.fileBytes),(0x4180ac,4)]

end ProvableZdr.Llama2c.BuildTokenizer.Machine
