import ProvableZdr.Mallocng.ScratchDepth.FileOwnerContract
import ProvableZdr.Mallocng.ScratchDepth.Interior.AllocatorRestart

namespace ProvableZdr.Mallocng.ScratchDepth.Interior
open LinuxUser

/-- On the first FILE malloc's matching physical RET, the successful allocation
    has the mapped owner in its returned heap even after accepted timer expiries. -/
theorem malloc_firstFileNativeReturn (rule : KernelState × Decision → Prop) :
    AdmittedReturn "malloc" (firstFileSpec rule)
      (fun l entry start stack => NativeReturn l entry start stack (firstFileSpec rule)) :=
  nativeReturn_of_contract (firstFile_satisfies rule) (by decide)
    (fun _ _ _ h => ⟨h.1.sys.ready.quiet,h.1.sys.ready.kvm⟩)
    (fun c => ⟨c.call.mem.current,rule,fun _ _ p => p.1,fun _ _ _ p seen => ⟨seen,p.2⟩⟩)
    (fun _ _ _ _ h => h.elim) (fun c o rs => ownerPost_expiry 720 True rule c rs o)

end ProvableZdr.Mallocng.ScratchDepth.Interior
