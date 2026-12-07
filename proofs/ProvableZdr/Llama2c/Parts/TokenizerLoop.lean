import ProvableZdr.Llama2c.BuildTokenizer.Machine.FreadCurrent
import ProvableZdr.Llama2c.BuildTokenizer.Machine.NullGame
import ProvableZdr.Llama2c.BuildTokenizer.Machine.ShortReadExit
import ProvableZdr.Llama2c.BuildTokenizer.Machine.TableMalloc
import ProvableZdr.Llama2c.BuildTokenizer.Machine.ReadCall
import ProvableZdr.Llama2c.BuildTokenizer.BuildRecord

/-! Concrete launch-uniform budget definitions for the `build_tokenizer`
    32,000-record loop (`tokLoopWalk` on `LoopFileState` + `LoopReadSeam`).

    - `loopRegularBudget l`: budget for `LoopReadSeam.regularRead` on
      `FreadCurrent.regularReadSpec` (`limit = 27`, discharged by
      `LoopReadProof.loopRegularRead`).
    - `loopNullBudget l`: budget for `LoopReadSeam.nullRead` on `NullRead.spec`
      (covers both the SIGSEGV fault exit and short-read exit).
    - `loopStageBudget l`: single-stage upper bound dominating all five record
      stages (`scoreRead`, `lengthRead`, `pieceMalloc`, `pieceRead`, `nulStore`). -/

namespace ProvableZdr.Llama2c.Parts.TokenizerLoop

open LinuxUserProofs.VM
open Composition Concrete Mallocng Img Llama2c.Calls Llama2c.BuildTokenizer.Machine

/-- Launch-uniform budget for a regular (`dst ≠ 0`) loop `fread` call of at most
    27 bytes on `FreadCurrent.regularReadSpec` over `freadClosure` (`LoopReadSeam.regularRead`). -/
noncomputable def loopRegularBudget (l : Launch) : Nat :=
  callsBudget image "fread" FreadCurrent.regularReadSpec 27 + 1 + armedCount l.initial.external

/-- Launch-uniform budget for a NULL-destination (`dst = 0`) loop `fread` call on
    `NullRead.spec`, covering both its SIGSEGV fault exit and its short-read exit (`LoopReadSeam.nullRead`). -/
noncomputable def loopNullBudget (l : Launch) : Nat :=
  callsBudget image "fread" NullRead.spec 27 + 147 + 1024 + 4 * armedCount l.initial.external

/-- Launch-uniform single-stage upper bound dominating all five tokenizer record
    stages (`scoreRead`, `lengthRead`, `pieceMalloc`, `pieceRead`, `nulStore`). -/
noncomputable def loopStageBudget (l : Launch) : Nat :=
  let A := armedCount l.initial.external
  let regArm := (shortReadBudget + A) + (2 + A) + loopRegularBudget l
  let readArm := max (loopNullBudget l) regArm
  let callMax := max (callLength .score) (max (callLength .length) (callLength .piece))
  let mallocArm := (callsBudget image "malloc" (mallocSpec replyRule) 0 + 1 + A) + (6 + A)
  max mallocArm (max (8 + 2 * A) (readArm + (callMax + A)))

end ProvableZdr.Llama2c.Parts.TokenizerLoop
