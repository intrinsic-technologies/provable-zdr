import ProvableZdr.Llama2c.BuildTokenizer.Machine.OpenStepDischarged
import ProvableZdr.Llama2c.BuildTokenizer.Machine.RecordLoop
import ProvableZdr.Llama2c.BuildTokenizer.Machine.BackClose
import ProvableZdr.Llama2c.Pipe.Device

/-! Assembly of the `build_tokenizer` part (`Composition.Parts.tokenizer`)
    and its `SiteInterval` companion (`PendingSiteIntervals.tokenizer`) against
    four named propositional inputs.

    **Discharged outright:**
    - Entry walk + `tablesStep` + `tokHeadExtra`;
    - B2 `OpenReady` (`OpenPostProof.openReady`), `OpenReceipts` (discharged
      via `OpenPostProof.openPostFailed`), and `FailedOpenExit`
      (`failedOpenExitOfCut`);
    - B3 header `fread` (`HeaderRead.headerRead`: `headerReadReady`,
      `headerReadPost`, `FreadCall.tokFreadToCut` over `freadClosure`, plus
      `shortReadExitOfCut`);
    - All five stages and 32,000-iteration walk of the record loop
      (`RecordLoop.tokLoopWalk` on `LoopFileState` + `LoopReadSeam`), with
      regular loop reads discharged by `LoopReadProof.loopRegularRead`.

    **Named propositional inputs:**
    1. `fopenCall : FopenCallAt openBudget` (`FopenCall.tokFopenToCut`);
    2. `frontExtra : FrontLoopExtra` (initial `LoopExtra` at `HeaderDone`, record 0);
    3. `LoopReadSeam.nullRead` (NULL-destination loop `fread`);
    4. `back` (`fclose` + block 21 epilogue from `LoopHead (LoopFileState ...)` at 32,000). -/

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine

open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.Main.BuildTokenizerSampler Mallocng Img

/-- Named inputs for assembling the `build_tokenizer` part and its
    site interval on `LoopFileState` + `tokLoopWalk` + `FopenCallAt`. -/
structure TokenizerRowInputs : Type 1 where
  /-- Launch-uniform `fopen("/t", "rb")` budget (`Parts.TokenizerStdio.openBudget`). -/
  openBudget : Launch → Nat
  /-- **Front `fopen`:** direct `fopen` handoff (`FopenCall.tokFopenToCut`). -/
  fopenCall : FopenCallAt openBudget
  fopenMemory : FopenMemory
  /-- **Front `LoopExtra`:** initial `LoopExtra` at `HeaderDone` (record `0`). -/
  frontExtra : FrontLoopExtra
  /-- Launch-uniform budget for regular (`dst ≠ 0`) loop `fread` (`loopRegularBudget`). -/
  loopRegularBudget : Launch → Nat
  /-- Launch-uniform budget for NULL (`dst = 0`) loop `fread` (`loopNullBudget`). -/
  loopNullBudget : Launch → Nat
  /-- **Piece loop read seam:** `regularRead` discharged by `LoopReadProof.loopRegularRead`;
      `nullRead` is a named input. -/
  loopSeam : ∀ (l : Launch) (entry : List Decision) (H₀ : HeapState),
    CutState l .tokenizer entry H₀ →
    LoopReadSeam (loopRegularBudget l) (loopNullBudget l) l entry H₀
  /-- Launch-uniform cost of the back half (`fclose` + block 21 epilogue, `backCost`). -/
  backCost : Launch → Nat
  /-- **Back half:** from the terminal enriched loop head (record 32,000 at block 20)
      through `fclose` and block 21 epilogue to `.tokenizerBack`. -/
  back : ∀ {l entry H₀ ds J fp},
    CutState l .tokenizer entry H₀ →
    PipeDevice l →
    LoopHead (LoopFileState l entry H₀) (TokFrame l entry H₀) l entry ds 32000 J fp →
    TokCont l entry ds (atPrefix l ds) (backCost l)

/-- Whole-row launch-uniform cost of `build_tokenizer` assembled from
    `TokenizerRowInputs`, discharged B1–`frontCost`, and `tokLoopWalk`. -/
noncomputable def tokenizerRowCost (inputs : TokenizerRowInputs) (l : Launch) : Nat :=
  (inputs.backCost l + tokLoopCost l (inputs.loopRegularBudget l) (inputs.loopNullBudget l) 32000) +
    (((4 + armedCount l.initial.external) + frontCost l (inputs.openBudget l)) +
      (15 + armedCount l.initial.external))

/-- From any physical `.tokenizer` cut, the composed row reaches
    `.tokenizerBack` within `tokenizerRowCost inputs l`. -/
theorem tokenizerRowRun (inputs : TokenizerRowInputs) {l entry H₀}
    (pipe : PipeDevice l)
    (cut : CutState l .tokenizer entry H₀)
    (here : Here carry l .tokenizer (atPrefix l entry))
    (ex : (Ladder.trace P l.initial entry).ending = .exhausted) :
    TokCont l entry entry (atPrefix l entry) (tokenizerRowCost inputs l) :=
  tokenizerEntryToLoopHead inputs.fopenCall inputs.fopenMemory inputs.frontExtra pipe cut here ex
    (b := inputs.backCost l + tokLoopCost l (inputs.loopRegularBudget l) (inputs.loopNullBudget l) 32000)
    (fun lh =>
      tokLoopWalk cut (inputs.loopSeam l entry H₀ cut) lh (fun lh' => inputs.back cut pipe lh'))

/-- Combined row theorem: both `SatisfiesCallsAt Concrete.carry l .tokenizer`
    and `SiteInterval l .tokenizer (some .tokenizerBack)` from `TokenizerRowInputs`
    and a launch `PipeDevice`. -/
theorem tokenizerRow (inputs : TokenizerRowInputs) (l : Launch) (pipe : PipeDevice l) :
    SatisfiesCallsAt carry l .tokenizer ∧ SiteInterval l .tokenizer (some .tokenizerBack) := by
  constructor
  · refine ⟨tokenizerRowCost inputs l, fun s here _ => ?_⟩
    obtain ⟨entry, H₀, ex, rfl, cut⟩ := here.2.1
    exact ⟨segmentOfToCut (tokenizerRowCost inputs l)
      (fun t ht => by subst ht; exact (tokenizerRowRun inputs pipe cut here ex).game),
      Nat.le_refl _⟩
  · apply SitesFrom.interval
    intro ds boundary ex
    obtain ⟨here, H₀, cut⟩ := boundary
    exact (tokenizerRowRun inputs pipe cut here ex).sites

/-- **part (`Composition.Parts.tokenizer`):** exact type required by
    `ProvableZdr.Llama2c.Composition.Parts.tokenizer`. -/
theorem tokenizerField (inputs : TokenizerRowInputs) :
    ∀ l, HeapRoom Concrete.accounts l → ShutdownWords l → PipeDevice l →
      SatisfiesCallsAt Concrete.carry l .tokenizer :=
  fun l _ _ pipe => (tokenizerRow inputs l pipe).1

/-- **Pending-site companion (`PendingSiteIntervals.tokenizer`):** exact type
    required by `ProvableZdr.Llama2c.Composition.PendingSiteIntervals.tokenizer` (independent of
    `HeapRoom` and `ShutdownWords`, using `Pipe.device l` to avoid circularity). -/
theorem tokenizerSites (inputs : TokenizerRowInputs) :
    ∀ l, SiteInterval l .tokenizer (some .tokenizerBack) :=
  fun l => (tokenizerRow inputs l (Pipe.device l)).2

/-- **Companion:** `SiteInterval` parameterized by the same composition
    hypotheses as `tokenizerField`. -/
theorem tokenizerFieldSites (inputs : TokenizerRowInputs) :
    ∀ l, HeapRoom Concrete.accounts l → ShutdownWords l → PipeDevice l →
      SiteInterval l .tokenizer (some .tokenizerBack) :=
  fun l _ _ pipe => (tokenizerRow inputs l pipe).2

/-- Direct part from `RowCompose.RowParts`, for callers already packaging
    the row in `RowParts`. -/
theorem tokenizerFieldOfRowParts (parts : ∀ l, PipeDevice l → RowParts l) :
    ∀ l, HeapRoom Concrete.accounts l → ShutdownWords l → PipeDevice l →
      SatisfiesCallsAt Concrete.carry l .tokenizer :=
  fun l _ _ pipe => (parts l pipe).satisfies.1

/-- Direct `PendingSiteIntervals.tokenizer` companion from `RowCompose.RowParts`. -/
theorem tokenizerSitesOfRowParts (parts : ∀ l, PipeDevice l → RowParts l) :
    ∀ l, SiteInterval l .tokenizer (some .tokenizerBack) :=
  fun l => (parts l (Pipe.device l)).satisfies.2

end ProvableZdr.Llama2c.BuildTokenizer.Machine
