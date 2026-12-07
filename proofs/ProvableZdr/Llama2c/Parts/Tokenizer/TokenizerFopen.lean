import ProvableZdr.Llama2c.BuildTokenizer.Machine.OpenStepDischarged
import ProvableZdr.Llama2c.Parts.TokenizerStdio
import ProvableZdr.Llama2c.Parts.Tokenizer.TokenizerFopen.FopenCall

namespace ProvableZdr.Llama2c.Parts.Tokenizer

open Llama2c.BuildTokenizer.Machine

/-- Direct `fopen("/t", "rb")` handoff (`FopenCall.tokFopenToCut`)
    within `Parts.TokenizerStdio.openBudget`, passing physical RET witnesses
    (`AllocatorInterior`, `NativeReplies`, `Running`, `ReturnThread`,
    `(Fopen.timerSpec l.tid).post`) to `OpenPostProof.openPostFailed`.
    This gives `OpenReceipts` and `FailedOpenExit` directly. -/
theorem tokenizerFopen : FopenCallAt Parts.TokenizerStdio.openBudget :=
  fun pre enter ex eqn ag run only floor closed0 heap0 envEq tokEq tokFile pages0 fits phys0 kern0 resume =>
    TokenizerFopen.tokFopenToCut pre enter ex eqn ag run only floor closed0 heap0 envEq tokEq tokFile pages0 fits phys0 kern0 resume

end ProvableZdr.Llama2c.Parts.Tokenizer
