import ProvableZdr.Mallocng.ScratchDepth.Interior.InvocationBound
import ProvableZdr.Mallocng.Public.Contract
import ProvableZdr.Mallocng.Free.Public

namespace ProvableZdr.Mallocng.ScratchDepth.Interior
open LinuxUser

/-- At every physical interior prefix of the exported malloc, RSP is at
    most its value on entry, including at the instruction that executes RET. -/
theorem malloc_stackBound (rule : KernelState × Decision → Prop) :
    AdmittedStackBound "malloc" (mallocSpec rule) :=
  admitted_of_contract (public_malloc_of_impl (Malloc.Public.malloc_satisfies rule)) (by decide)
    (fun _ _ _ p => ⟨p.1.sys.ready.quiet,p.1.sys.ready.kvm⟩)
    (fun c => ⟨c.call.mem.current,rule,fun _ _ p => p.1⟩) (fun _ _ _ _ h => h.elim)

end ProvableZdr.Mallocng.ScratchDepth.Interior
