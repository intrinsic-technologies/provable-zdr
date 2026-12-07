import ProvableZdr.Llama2c.BuildTokenizer.BuildMainStack
import ProvableZdr.Llama2c.Main.Cleanup.Resources
import ProvableZdr.Llama2c.Calls.HeapApart

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng Musl.Stdio Composition Concrete Llama2c.Main.Cleanup Build

/-- Protect the existing checkpoint mapping as well as the tables' caller
    bank. Each new heap region then remains separate from that mapping. -/
theorem tableModelKeep {l H m caller v keep p}
    (start : MainHeap caller v m (heapEnv l) H 0x418078 keep 32712 56)
    (layout : ReadCheckpoint.StdioLayout (heapEnv l) 0x418078 caller.rsp 32712 56)
    (model : MappedModel l H m p) :
    MainHeap caller v m (heapEnv l) H 0x418078 ((p,mappingLength)::keep) 32712 56 := by
  have off {r : Range} (foreign : FileHeap.Foreign (heapEnv l) r.1 r.2) : NumDisjoint (p,mappingLength) r := by
    obtain ⟨area,mem,lo,hi⟩ := foreign
    exact NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ ⟨lo,hi⟩ (model.2.2.1 area mem)
  have ctx : FileHeap.Foreign (heapEnv l) ctxAddr ctxSize := ⟨_,layout.dataSeg,by decide,by decide⟩
  have errno : FileHeap.Foreign (heapEnv l) (errnoAddr 0x418078) 4 := ⟨_,layout.dataSeg,by decide,by decide⟩
  have scratch : FileHeap.Foreign (heapEnv l) (caller.rsp-2080) stackScratch :=
    start.heap.window.foreignAt layout.stackForeign (k:=2080) (by decide) (by decide)
  refine {start with heap := { start.heap with keepOff := ?_, keepMapped := ?_ }, retained := ?_ }
  · intro r hr
    rcases List.mem_cons.mp hr with rfl | old
    · exact ⟨model.2.2.2.1,off (r:=(ctxAddr,ctxSize)) ctx,off (r:=(errnoAddr 0x418078,4)) errno⟩
    · exact start.heap.keepOff r old
  · intro r hr
    rcases List.mem_cons.mp hr with rfl | old
    · exact model.2.2.2.2
    · exact start.heap.keepMapped r old
  · intro r hr
    rcases List.mem_cons.mp hr with rfl | old
    · exact off (r:=(caller.rsp-2080,stackScratch)) scratch
    · exact start.retained r old

theorem mappingAfterTable {l H m p} {hc : HeapCall} {o J}
    (old : MappedModel l H m p) (keep : (p,mappingLength) ∈ hc.keep) (post : HeapPost hc o J) :
    MappedModel l J o.store p := by
  obtain ⟨apart,read⟩ := post.keepAfter _ keep
  exact ⟨old.1,old.2.1,old.2.2.1,apart,read⟩

end ProvableZdr.Llama2c.BuildTokenizer.Machine
