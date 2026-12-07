import ProvableZdr.Mallocng.ScratchDepth.Interior.InvocationBound
import ProvableZdr.Mallocng.Free.Public

namespace ProvableZdr.Mallocng.ScratchDepth.Interior
open LinuxUser

/-- The exported free preserves the entry RSP upper bound through each
    nested release and accepted kernel decision before its outer RET. -/
theorem free_stackBound (rule : KernelState × Decision → Prop) :
    AdmittedStackBound "free" (freeSpec rule) :=
  admitted_of_contract (public_free_satisfies rule) (by decide)
    (fun _ _ _ p => ⟨p.1.sys.ready.quiet,p.1.sys.ready.kvm⟩)
    (fun c => ⟨c.call.mem.current,rule,fun _ _ p => p.1⟩) (fun _ _ _ _ h => h.elim)

end ProvableZdr.Mallocng.ScratchDepth.Interior
