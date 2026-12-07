import ProvableZdr.Mallocng.ScratchDepth.Interior.ClosureWalk
import ProvableZdr.Mallocng.Public.Contract

namespace ProvableZdr.Mallocng.ScratchDepth.Interior
open LinuxUser

/-- Apply the malloc owner's function-indexed PC table to the physical walk. -/
theorem malloc_interiorPC (C : ClosureCertificate) (site : C.Member "malloc")
    (rule : KernelState × Decision → Prop) : AdmittedProperty "malloc" (mallocSpec rule) C.InteriorPC :=
  C.ofContract (public_malloc_of_impl (Malloc.Public.malloc_satisfies rule)) site (by decide)
    (fun _ _ _ p => ⟨p.1.sys.ready.quiet,p.1.sys.ready.kvm⟩)
    (fun c => ⟨c.call.mem.current,rule,fun _ _ p => p.1⟩) (fun _ _ _ _ h => h.elim)

end ProvableZdr.Mallocng.ScratchDepth.Interior
