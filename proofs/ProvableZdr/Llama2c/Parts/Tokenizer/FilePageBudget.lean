import ProvableZdr.Llama2c.Parts.Tokenizer.FilePageBudget.FileBudget
import ProvableZdr.Llama2c.BuildTokenizer.Machine.LoopExtra

namespace ProvableZdr.Llama2c.Parts.Tokenizer

open LinuxUserProofs.VM Spec Composition Concrete CallLegs Mallocng
open Llama2c.BuildTokenizer.Machine Llama2c.Main.BuildTokenizerSampler Musl.Stdio

/-- Bound the FILE free call and preserve its prompt byte. -/
theorem filePageBudget {l entry H₀ ds J fp}
    (cut : CutState l .tokenizer entry H₀)
    (head : LoopHead (FileState l) (TokFrame l entry H₀) l entry ds 32000 J fp)
    (extra : LoopExtra l entry H₀ ds J (atPrefix l ds) fp 32000)
    (consumed : Fflush.consumed (atPrefix l ds).external fp)
    (closed : heapCallsClosed l ds) :
    Free.FileNtfFrame → FilePageBudget (FileHeap.rule l.tid) := by
  exact Free.filePageBudget_of_frame _

end ProvableZdr.Llama2c.Parts.Tokenizer
