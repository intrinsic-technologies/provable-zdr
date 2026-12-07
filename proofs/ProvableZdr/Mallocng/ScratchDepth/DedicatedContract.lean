import ProvableZdr.Mallocng.ScratchDepth.MallocDedicated
import ProvableZdr.Mallocng.Public.Promote
import ProvableZdr.Mallocng.Public.MetaEntry
import ProvableZdr.Mallocng.Public.MetaRefinement
import ProvableZdr.Mallocng.Public.MetaProtected

namespace ProvableZdr.Mallocng.ScratchDepth

open LinuxUser LinuxUserProofs.VM ProvableZdr.Llama2c.Img Malloc.Public

/-- At the exported malloc entry, requests at least the mmap threshold have a
336-byte stack allowance in the frame of every permitted return. -/
theorem public_malloc_dedicated_scratch_le (Rule : KernelState × Decision → Prop) :
    SatisfiesCalls image "malloc" (dedicatedMallocSpec Rule) :=
  public_dedicated_of_meta promote publicMetaRoom.dedicated (refined (refined AM.am_satisfies_sites amDF) am_frame) Rule

end ProvableZdr.Mallocng.ScratchDepth
