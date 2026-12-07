import ProvableZdr.Llama2c.Calls.AllocatorReplies.Safety
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.ClosureWrites
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.NativeNextPage
import ProvableZdr.Mallocng.ScratchDepth.Interior.PhysicalFacts

namespace ProvableZdr.Llama2c.Calls.AllocatorReplies
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Mallocng.ScratchDepth.Interior Llama2c.Main.BuildTokenizerSampler Img

/-- The caller can continue past an ordinary instruction, including a RET
    which leaves the allocator. The write certificate protects file pages. -/
theorem PhysicalFacts.instruction {l x y t u} (src : PhysicalFacts l x.machine)
    (rules : BodyKeeps t.cursor.body) (ag : Agrees instrs.lifting x) (run : Running x l.tid t)
    (ag' : Agrees instrs.lifting y) (run' : Running y l.tid u) (inst : t.step image = .next u) :
    PhysicalFacts l y.machine := by
  have from_ := (running_relation ag run).store
  have to_ := (running_relation ag' run').store
  have files : Files x.machine.external t.cursor.store := by
    rw [from_]
    exact ⟨src.apart,rfl,fun _ _ _ _ => rfl⟩
  have kept := rules.next files inst
  have store := thread_step_store inst
  have pages := threadNextPage inst
  rw [from_,to_] at store pages
  rw [to_] at kept
  have space : Memory.space y.machine.external = Memory.space x.machine.external := by rw [store]; rfl
  apply src.backing store kept.2 _ kept.1
  exact ⟨fun p hp => pages ▸ src.space.allocated.files p (kept.2.1 ▸ hp),
    fun a p off found => pages ▸ src.space.allocated.mapped a p off (space ▸ found)⟩

end ProvableZdr.Llama2c.Calls.AllocatorReplies
