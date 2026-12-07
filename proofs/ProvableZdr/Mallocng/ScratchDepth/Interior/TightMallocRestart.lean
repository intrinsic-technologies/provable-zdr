import ProvableZdr.Mallocng.ScratchDepth.Interior.AllocatorRestart
import ProvableZdr.Mallocng.ScratchDepth.MallocContract

namespace ProvableZdr.Mallocng.ScratchDepth.Interior
open LinuxUser

/-- The exported malloc restarts at every accepted expiry and gives the
    720-byte heap frame at its first matching physical RET. -/
theorem malloc_tightNativeReturn (rule : KernelState × Decision → Prop) :
    AdmittedReturn "malloc" (mallocTightSpec 720 rule)
      (fun l entry start stack => NativeReturn l entry start stack (mallocTightSpec 720 rule)) :=
  nativeReturn_of_contract (malloc_scratch_le rule) (by decide)
    (fun _ _ _ h => ⟨h.1.sys.ready.quiet,h.1.sys.ready.kvm⟩)
    (fun c => ⟨c.call.mem.current,rule,fun _ _ p => p.1,fun _ _ _ p seen => ⟨seen,p.2⟩⟩)
    (fun _ _ _ _ h => h.elim) (fun c o rs => malloc_expiry_at_depth 720 rule c rs o)

end ProvableZdr.Mallocng.ScratchDepth.Interior
