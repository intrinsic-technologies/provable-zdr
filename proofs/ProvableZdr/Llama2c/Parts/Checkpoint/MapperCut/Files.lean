import ProvableZdr.Llama2c.Parts.Checkpoint.TokenizerStackBound
import ProvableZdr.Llama2c.BuildTokenizer.Machine.FrontInodes

namespace ProvableZdr.Llama2c.Parts.Checkpoint.MapperCut

open X86Proofs LinuxUser LinuxUserProofs Composition Composition.Concrete
open Llama2c.ReadCheckpoint Llama2c.ReadCheckpoint.CheckpointReadObligations

/-- Select the heap of this prefix together with its initialization state,
    stdio exit table and tokenizer pathname in main's coordinates. -/
theorem files {l ds0 H0 ds s} (frame : ReaderFrame l ds0 H0 .mapped ds s)
    (current : s.external.current = some l.tid) :
    ∃ H, HeapAt l ds H ∧ BudgetAt l .weights H ∧ H.ctx.initDone ≠ 0 ∧
      Concrete.StdioInv l s H ∧ Llama2c.Main.Exit.ExitFileTable [] s.external ∧
      CheckpointFiles l H s (readerSp l ds0 + 24) := by
  obtain ⟨H, heap, ⟨budget, initialized⟩, stdio, exitTable, fd, table, selected, free⟩ := frame.files
  have physical := Calls.AllocatorReplies.PhysicalFacts.entry frame.physical.1 frame.physical.2 frame.kernel.toKernelStore current
  exact ⟨H, heap, budget, initialized, stdio, exitTable, checkpointTokenizerPath frame (frame.at_ ▸ heap.inv),
    fd, ⟨table, selected, free 4 (by decide), fun fd hi => free fd (Nat.le_of_lt hi)⟩,
    Llama2c.BuildTokenizer.Machine.tokenizerUnmapped physical, frame.statics.zero⟩

end ProvableZdr.Llama2c.Parts.Checkpoint.MapperCut
