import ProvableZdr.Mallocng.ScratchDepth.Interior.AllocatorRestart
import ProvableZdr.Mallocng.ScratchDepth.FreePublic

namespace ProvableZdr.Mallocng.ScratchDepth.Interior
open LinuxUser

/-- On the mapped allocation or null branch, the exported free gives its
    112-byte frame at the first physical RET and restarts across expiry. -/
theorem free_tightNativeReturn (rule : KernelState × Decision → Prop) :
    AdmittedReturn "free" (Free.mappedFreeSpec rule)
      (fun l entry start stack => NativeReturn l entry start stack (Free.mappedFreeSpec rule)) :=
  nativeReturn_of_contract (free_mapped_scratch_le rule) (by decide)
    (fun _ _ _ h => ⟨h.1.sys.ready.quiet,h.1.sys.ready.kvm⟩)
    (fun c => ⟨c.call.mem.current,rule,fun _ _ p => p.1.1,fun _ _ _ p seen => ⟨⟨seen,p.1.2⟩,p.2⟩⟩)
    (fun _ _ _ _ h => h.elim) (fun c o rs => Free.mappedFree_expiry rule c rs o)

end ProvableZdr.Mallocng.ScratchDepth.Interior
