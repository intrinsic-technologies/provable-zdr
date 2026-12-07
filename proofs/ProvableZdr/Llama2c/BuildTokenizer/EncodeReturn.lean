import ProvableZdr.Llama2c.BuildTokenizer.EncodeRelease
import ProvableZdr.Llama2c.BuildTokenizer.EncodeSequence
import ProvableZdr.Llama2c.ChatLoop.Loop.Encode
import ProvableZdr.Llama2c.Musl.Stdio.HeapKeptRange
import ProvableZdr.Llama2c.Musl.Stdio.HeapAllocation

namespace ProvableZdr.Llama2c.BuildTokenizer.Encode
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Llama2c.ChatLoop Mallocng Musl.Stdio

/-- Scratch free keeps the live chat allocation and the scalar count on the
    caller stack. Each output cell is read back in the allocator's return store. -/
theorem Stored.afterFree {hc : HeapCall} {o H array num ids} (old : Stored hc.call.mem array num ids)
    (cap : ids.length≤1152) (post : HeapPost hc o H freeScratch none)
    (keep : BytesKept hc.call.mem o.store H.allocs) (owned : (array,4608)∈H.allocs)
    (count : FileHeap.Covered hc.keep num 4) : Stored o.store array num ids := by
  obtain ⟨base,size,off,member,eq,fit⟩ := count
  have same : memLoad o.store num 32=memLoad hc.call.mem num 32 := by
    rw [eq]; exact FileHeap.fieldKept (bits:=32) post.keep member fit
  refine ⟨(FileHeap.allocationAccess post.inv owned).1,same.trans old.number,?_⟩
  intro i hi
  exact (FileHeap.fieldKept (off:=4*i) (bits:=32) keep owned (by omega)).trans (old.cells i hi)

end ProvableZdr.Llama2c.BuildTokenizer.Encode
