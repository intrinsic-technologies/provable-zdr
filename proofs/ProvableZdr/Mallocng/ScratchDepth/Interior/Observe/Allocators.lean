import ProvableZdr.Mallocng.ScratchDepth.Interior.Observe.Free
import ProvableZdr.Mallocng.ScratchDepth.Interior.AllocatorFacts
import ProvableZdr.Mallocng.ScratchDepth.Interior.Observe.OtherSymbols

namespace ProvableZdr.Mallocng.ScratchDepth.Interior
open X86Proofs.VM LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img

private theorem symbols (f : Sym) (member : f ∈ allocatorNames) : Observe.Symbol f := by
  simp only [allocatorNames,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Observe.symbolErrnoLocation
  · exact Observe.symbolLibcFree
  · exact Observe.symbolLibcMallocImpl
  · exact Observe.symbolLock
  · exact Observe.symbolMallocAllocMeta
  · exact Observe.symbolMallocAllzerop
  · exact Observe.symbolMmap
  · exact Observe.symbolMprotect
  · exact Observe.symbolMunmap
  · exact Observe.symbolSyscallRet
  · exact Observe.symbolUnlock
  · exact Observe.symbolVmWait
  · exact Observe.symbolAllocSlot
  · exact Observe.symbolCalloc
  · exact Observe.symbolFree
  · exact Observe.symbolGetMeta
  · exact Observe.symbolMalloc
  · exact Observe.symbolMemcpy
  · exact Observe.symbolMemset
  · exact Observe.symbolNontrivialFree

/-- All accepted user instructions in the physical malloc invocation satisfy the observation rule. -/
theorem malloc_observedInteriorFacts (rule : KernelState × Decision → Prop) :
    AdmittedProperty "malloc" (mallocSpec rule) Observe.Facts := by
  intro l entry start stack c args t pre enter ag run only floor sockets zombies
  have walk := admitted_walk (public_malloc_of_impl (Malloc.Public.malloc_satisfies rule)) (by decide)
    (fun _ _ _ p => ⟨p.1.sys.ready.quiet,p.1.sys.ready.kvm⟩)
    (fun c => ⟨c.call.mem.current,rule,fun _ _ p => p.1⟩) (fun _ _ _ _ h => h.elim)
    l entry start stack c args t pre enter ag run only floor sockets zombies
  exact ⟨walk.stackBound,walk.protectAnon,Observe.ofWalk symbols walk⟩

/-- All accepted user instructions in the physical calloc invocation satisfy the observation rule. -/
theorem calloc_observedInteriorFacts (rule : KernelState × Decision → Prop) :
    AdmittedProperty "calloc" (callocSpec rule) Observe.Facts := by
  intro l entry start stack c args t pre enter ag run only floor sockets zombies
  have walk := admitted_walk (Calloc.calloc_satisfies (Malloc.Public.malloc_satisfies rule)) (by decide)
    (fun _ _ _ p => ⟨p.1.sys.ready.quiet,p.1.sys.ready.kvm⟩)
    (fun c => ⟨c.call.mem.current,rule,fun _ _ p => p.1⟩) (fun _ _ _ _ h => h.elim)
    l entry start stack c args t pre enter ag run only floor sockets zombies
  exact ⟨walk.stackBound,walk.protectAnon,Observe.ofWalk symbols walk⟩

end ProvableZdr.Mallocng.ScratchDepth.Interior
