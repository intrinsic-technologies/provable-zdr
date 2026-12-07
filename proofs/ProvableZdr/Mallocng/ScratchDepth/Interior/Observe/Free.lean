import ProvableZdr.Mallocng.ScratchDepth.Interior.Observe.Facts
import ProvableZdr.Mallocng.ScratchDepth.Interior.FreeInteriorPC
import ProvableZdr.Mallocng.ScratchDepth.Interior.Observe.FreeSymbols

namespace ProvableZdr.Mallocng.ScratchDepth.Interior
open X86Proofs.VM LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img

private theorem freeSymbols (f : Sym) (member : FreeReach.certificate.Member f) : Observe.Symbol f := by
  change 0 < FreeReach.blockCount f at member
  unfold FreeReach.blockCount at member
  split at member
  · exact Observe.symbolFree
  · exact Observe.symbolLibcFree
  · exact Observe.symbolGetMeta
  · exact Observe.symbolNontrivialFree
  · exact Observe.symbolUnlock
  · exact Observe.symbolErrnoLocation
  · exact Observe.symbolMunmap
  · exact Observe.symbolVmWait
  · exact Observe.symbolSyscallRet
  · exact Observe.symbolLock
  · contradiction

/-- Every instruction executed inside free, through the matching RET, satisfies
    the observation rule in its physical pre-instruction state. -/
theorem free_observedInteriorFacts (rule : KernelState × Decision → Prop) :
    AdmittedProperty "free" (freeSpec rule) Observe.Facts := by
  intro l entry start stack c args t pre enter ag run only floor sockets zombies
  have walk := admitted_walk (public_free_satisfies rule) (by decide)
    (fun _ _ _ p => ⟨p.1.sys.ready.quiet,p.1.sys.ready.kvm⟩)
    (fun c => ⟨c.call.mem.current,rule,fun _ _ p => p.1⟩) (fun _ _ _ _ h => h.elim)
    l entry start stack c args t pre enter ag run only floor sockets zombies
  have startIn : FreeReach.certificate.InFunction stack t := by
    obtain ⟨_,_,_,_,rfl⟩ := Thread.enterFn_eq_some enter
    exact ⟨show FreeReach.certificate.Member "free" from by decide,.root⟩
  exact ⟨walk.stackBound,walk.protectAnon,Observe.ofClosure freeSymbols walk (ClosureCertificate.ofWalk walk run startIn)⟩

end ProvableZdr.Mallocng.ScratchDepth.Interior
