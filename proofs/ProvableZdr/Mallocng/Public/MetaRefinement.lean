import ProvableZdr.Mallocng.Public.Dedicated
import ProvableZdr.Mallocng.AllocMeta.Entry

namespace ProvableZdr.Mallocng.Malloc.Public
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img

/-- The verified metadata allocator returns with DF clear at the original instruction budget. -/
theorem amDF : RefineCall "__malloc_alloc_meta" amSiteSpec amDFSpec :=
  amDF_of_post fun _ post => post.df

end ProvableZdr.Mallocng.Malloc.Public
