import ProvableZdr.Llama2c.BuildTokenizer.Machine.FrontBound
import ProvableZdr.Llama2c.Main.BuildTransformer.Prefix
import ProvableZdr.Llama2c.Game.Carry

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine
open LinuxUser Composition Concrete CallLegs

/-- Block 0 reaches the public vocabulary malloc before any new receipt can
    finish. The source PCs in the half-open prefix include all scheduler and
    accepted timer decisions before the CALL. -/
theorem vocabEntryReceipts {l entry H turns} (cut : CutState l .tokenizer entry H)
    (prologue : OutsidePrefix l entry turns) : FrontBound l (entry ++ turns) 0 :=
  (FrontBound.entry cut.extra.2).ordinary cut.closed prologue.noEntry

end ProvableZdr.Llama2c.BuildTokenizer.Machine
