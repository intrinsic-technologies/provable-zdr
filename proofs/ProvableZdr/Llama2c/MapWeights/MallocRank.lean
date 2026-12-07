import ProvableZdr.Mallocng.ScratchDepth.Interior.TightMallocRestart

namespace ProvableZdr.Llama2c.MapWeights
open LinuxUser Mallocng ScratchDepth ScratchDepth.Interior

/-- Each mapper allocation keeps the restart rank and the 720-byte post on the
    same invocation, including an expiry immediately before its first RET. -/
theorem tightMallocRank (rule : KernelState × Decision → Prop) :
    AdmittedReturn "malloc" (mallocTightSpec 720 rule)
      (fun l entry start stack => RankedReturn l entry start stack (mallocTightSpec 720 rule)) :=
  rankedReturn_of_contract (malloc_scratch_le rule) (by decide)
    (fun _ _ _ h => ⟨h.1.sys.ready.quiet,h.1.sys.ready.kvm⟩)
    (fun c => ⟨c.call.mem.current,rule,fun _ _ post => post.1,fun _ _ _ post seen => ⟨seen,post.2⟩⟩)
    (fun _ _ _ _ h => h.elim) (fun c o rs => malloc_expiry_at_depth 720 rule c rs o)

end ProvableZdr.Llama2c.MapWeights
