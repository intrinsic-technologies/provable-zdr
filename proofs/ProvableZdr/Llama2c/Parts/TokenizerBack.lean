import ProvableZdr.Llama2c.Game.Carry
import ProvableZdr.Mallocng.Free.Contract

namespace ProvableZdr.Llama2c.Parts.TokenizerBack

open LinuxUserProofs.VM ProvableZdr.Llama2c.Composition ProvableZdr.Mallocng

/-- Combined budget of `build_tokenizer` block 20 (`2`), the 6-stage `fclose(fp)` interior (`41 + (29 + 1) + 46 + 4 + 2 + (1 + 65275 + Free.mappedBudget + 1) + 6`), and block 21 epilogue (`8`), plus one `armedCount l.initial.external` timer margin per stage (`9`), terminating in `RowReturn.finishAt` (`0`). -/
noncomputable def backCost (l : Launch) : Nat :=
  65416 + Free.mappedBudget + 9 * armedCount l.initial.external

end ProvableZdr.Llama2c.Parts.TokenizerBack
