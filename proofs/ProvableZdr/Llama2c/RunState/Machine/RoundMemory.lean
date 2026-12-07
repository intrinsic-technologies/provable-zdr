import ProvableZdr.Llama2c.RunState.Machine.CallocPhysical

namespace ProvableZdr.Llama2c.RunState.Machine
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img Spec Composition Composition.Concrete Composition.CallLegs Mallocng ScratchDepth.Interior

/-- RET keeps the existing address space and the file/pipe frame. The
    allocator post supplies allocation and file-page separation in its store. -/
theorem memoryAtFieldReturn {l : Launch} {s x y t v o stack c J f}
    (entry : Calls.AllocatorReplies.PhysicalFacts l s) (input : c.call.mem=s.external)
    (before : Calls.AllocatorReplies.PhysicalFacts l x.machine)
    (ag : Agrees instrs.lifting x) (run : Running x l.tid t)
    (ret : ReturnThread image stack o t) (pop : Thread.ret image stack o=.next v)
    (good : Agrees instrs.lifting y) (back : Running y l.tid v)
    (hp : HeapPost c o J callocScratch (some (Field.bytes f))) : Calls.AllocatorReplies.PhysicalFacts l y.machine := by
  have store : y.machine.external=o.store := (running_relation good back).store.symm.trans (ret_store pop)
  have same := thread_step_store (ret.step.trans pop)
  rw [(running_relation ag run).store,(running_relation good back).store] at same
  have files : Ladder.FileSystemUnchanged s y.machine := by
    change y.machine.external.fileSystem=s.external.fileSystem ∧ _
    rw [store,←input];exact hp.frame.files
  apply before.backing same _ (store ▸ hp.sys.allocated) (store ▸ hp.sys.files)
  refine ⟨by rw [same],?_⟩
  intro p member off bound
  have initial := before.safe.files.1 ▸ member
  exact (files.2 _ (entry.safe.files.1 ▸ initial) _ bound).trans
    ((entry.safe.files.2 _ initial _ bound).trans (before.safe.files.2 _ initial _ bound).symm)

end ProvableZdr.Llama2c.RunState.Machine
