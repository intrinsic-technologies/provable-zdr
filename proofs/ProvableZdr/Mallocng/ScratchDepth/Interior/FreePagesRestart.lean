import ProvableZdr.Mallocng.ScratchDepth.Interior.TightFreeRestart

namespace ProvableZdr.Mallocng.ScratchDepth.Interior
open LinuxUser

/-- The same physical first return supplies both the 112-byte free contract
    and the effect of free on the page table, including retired regions. -/
theorem free_pagesNativeReturn (rule : KernelState × Decision → Prop) :
    AdmittedReturn "free" (Free.mappedFreePagesSpec rule)
      (fun l entry start stack => NativeReturn l entry start stack (Free.mappedFreePagesSpec rule)) :=
  nativeReturn_of_contract (free_mapped_pages rule) (by decide)
    (fun _ _ _ h => ⟨h.1.sys.ready.quiet,h.1.sys.ready.kvm⟩)
    (fun c => ⟨c.call.mem.current,rule,fun _ _ p => p.1.1.1,
      fun _ _ _ p seen => ⟨⟨⟨seen,p.1.1.2⟩,p.1.2⟩,p.2⟩⟩)
    (fun _ _ _ _ h => h.elim) (fun c o rs => Free.mappedFreePages_expiry rule c rs o)

end ProvableZdr.Mallocng.ScratchDepth.Interior
