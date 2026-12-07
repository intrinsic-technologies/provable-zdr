import ProvableZdr.Mallocng.ScratchDepth.Interior.ProtectInterior
import ProvableZdr.Mallocng.Public.Contract
import ProvableZdr.Mallocng.Calloc.Contract
import ProvableZdr.Mallocng.Free.Public

namespace ProvableZdr.Mallocng.ScratchDepth.Interior
open LinuxUser

/-- The exported malloc bounds RSP and targets one private anonymous page at each completed mprotect. -/
theorem malloc_interiorFacts (rule : KernelState × Decision → Prop) :
    AdmittedAllocatorFacts "malloc" (mallocSpec rule) :=
  admittedFacts_of_contract (public_malloc_of_impl (Malloc.Public.malloc_satisfies rule)) (by decide)
    (fun _ _ _ p => ⟨p.1.sys.ready.quiet,p.1.sys.ready.kvm⟩)
    (fun c => ⟨c.call.mem.current,rule,fun _ _ p => p.1⟩) (fun _ _ _ _ h => h.elim)


/-- The exported calloc retains both guarantees through its nested malloc. -/
theorem calloc_interiorFacts (rule : KernelState × Decision → Prop) :
    AdmittedAllocatorFacts "calloc" (callocSpec rule) :=
  admittedFacts_of_contract (Calloc.calloc_satisfies (Malloc.Public.malloc_satisfies rule)) (by decide)
    (fun _ _ _ p => ⟨p.1.sys.ready.quiet,p.1.sys.ready.kvm⟩)
    (fun c => ⟨c.call.mem.current,rule,fun _ _ p => p.1⟩) (fun _ _ _ _ h => h.elim)


/-- The exported free bounds RSP and carries the same per-reply mapping guarantee. -/
theorem free_interiorFacts (rule : KernelState × Decision → Prop) :
    AdmittedAllocatorFacts "free" (freeSpec rule) :=
  admittedFacts_of_contract (public_free_satisfies rule) (by decide)
    (fun _ _ _ p => ⟨p.1.sys.ready.quiet,p.1.sys.ready.kvm⟩)
    (fun c => ⟨c.call.mem.current,rule,fun _ _ p => p.1⟩) (fun _ _ _ _ h => h.elim)


end ProvableZdr.Mallocng.ScratchDepth.Interior
