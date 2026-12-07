import ProvableZdr.Llama2c.BuildTokenizer.BuildRecordRead
import ProvableZdr.Llama2c.ReadCheckpoint.FreadTask

namespace ProvableZdr.Llama2c.BuildTokenizer.Build
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Llama2c.Calls Mallocng
open Llama2c.ReadCheckpoint (FreadTask)

/-- The FILE list, descriptor, frozen inode, payload bytes and original task
    stay synchronized at the actual return, even when a refill has fetched
    a suffix for the next record. -/
theorem RecordFile.afterFread {e pages H c pos left o log}
    (start : RecordFile e pages H c.mem (Fread.fp c) pos left)
    (item : File.Item c e.streams.tok pos left pages Spec.Llama2c.tokBytes.toList e.initial)
    (post : Fread.regularSpec.post c o log) (yes : word o.values 0=1) :
    (∃ next, RecordFile e pages H o.store (Fread.fp c) (pos+(Fread.size c).toNat) next) ∧
      HeapSys o.store ∧ ∀ i<(Fread.size c).toNat,
        memLoad o.store (Fread.dst c+BitVec.ofNat 64 i) 8=(Spec.Llama2c.tokBytes.toList.getD (pos+i) 0).toBitVec := by
  have live := post.2.1.preserve item.ready.entry item.streams start.streams
  have task := FreadTask.result start.single start.timer post.2.1
  have h := (File.result item.room item.ready item.source item.file item.cursor post).1 yes
  obtain ⟨next,cursor,_⟩ := h.cursor
  exact ⟨⟨next,live,cursor,h.image,h.tree,task.single,task.space ▸ start.fresh,task.space ▸ start.zero,
    task.current.trans start.current,task.timer,start.process.fread post.2.1⟩,h.sys,h.destination⟩

/-- A short item leaves the one live stream consumed and drained, with
    the current task still selected and no armed timer for the diagnostic. -/
theorem RecordFile.shortFread {e pages H c pos left o log}
    (start : RecordFile e pages H c.mem (Fread.fp c) pos left)
    (item : File.Item c e.streams.tok pos left pages Spec.Llama2c.tokBytes.toList e.initial)
    (post : Fread.regularSpec.post c o log) (no : word o.values 0=0) :
    StdioInv e.streams (FileHeap.owns H) [⟨Fread.fp c,.tokenizer⟩] e.phase o.store ∧
      FreadTask c.mem o.store ∧ ExitFile.consumed o.store (Fread.fp c) ∧ ExitFile.drained o.store (Fread.fp c) :=
  ⟨post.2.1.preserve item.ready.entry item.streams start.streams,
    FreadTask.result start.single start.timer post.2.1,(File.result item.room item.ready item.source item.file item.cursor post).2 no⟩

end ProvableZdr.Llama2c.BuildTokenizer.Build
