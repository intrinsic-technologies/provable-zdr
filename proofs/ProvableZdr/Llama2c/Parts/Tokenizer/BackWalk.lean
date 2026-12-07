import ProvableZdr.Llama2c.Parts.Tokenizer.FilePageBudget
import ProvableZdr.Llama2c.Parts.Tokenizer.BackPrepare
import ProvableZdr.Llama2c.Parts.Tokenizer.BackEpilogueReads
import ProvableZdr.Llama2c.Parts.Tokenizer.BackRowReturn
import ProvableZdr.Llama2c.Parts.Tokenizer.FileNtfFrame
import ProvableZdr.Llama2c.Parts.Tokenizer.BackLocals
import ProvableZdr.Llama2c.Parts.Tokenizer.BackObjects

namespace ProvableZdr.Llama2c.Parts.Tokenizer

open LinuxUserProofs.VM Spec Composition Concrete CallLegs Mallocng
open Llama2c.BuildTokenizer.Machine Llama2c.Main.BuildTokenizerSampler Musl.Stdio

/-- Walk block 20, close the consumed tokenizer FILE, and return
    through block 21 within the back-half budget. -/
theorem tokenizerBackWalk {l entry H₀ ds J fp}
    (cut : CutState l .tokenizer entry H₀)
    (head : LoopHead (FileState l) (TokFrame l entry H₀) l entry ds 32000 J fp)
    (extra : LoopExtra l entry H₀ ds J (atPrefix l ds) fp 32000)
    (consumed : Fflush.consumed (atPrefix l ds).external fp)
    (closed : heapCallsClosed l ds) :
    TokCont l entry ds (atPrefix l ds) (Parts.TokenizerBack.backCost l) := by
  have frame := fileNtfFrame cut head extra consumed closed
  exact BackFacts.backOfFacts cut head extra
    (filePageBudget cut head extra consumed closed frame)
    (backPrepare cut head extra consumed closed) (backEpilogueReads cut head extra consumed closed)
    (backLocals cut head extra consumed closed) (backObjects cut head extra consumed closed)
    (backRowReturn cut head extra consumed closed)

end ProvableZdr.Llama2c.Parts.Tokenizer
