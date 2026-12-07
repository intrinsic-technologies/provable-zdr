import ProvableZdr.Llama2c.BuildTokenizer.Machine.RecordReadStages

/-! Complete 32,000-iteration tokenizer record loop (`recordStep` and
    `tokLoopWalk`) composing all five stages end-to-end:
    1. `scoreReadStage` (`LoopHead i` → `ScorePhase i`, or NULL score read / short read);
    2. `lengthReadStage` (`ScorePhase i` → `LengthPhase i`, or short read);
    3. `pieceMallocStage` (`LengthPhase i` → `MallocPhase i`, keeping both NULL and non-NULL);
    4. `pieceReadStage` (`MallocPhase i` → `PiecePhase i`, or NULL-vocab fault at `0x4044a4`,
       NULL piece read, or short read);
    5. `nulStoreStage` (`PiecePhase i` → `LoopHead (i + 1)`).

    Every stage budget depends only on `(l, regularBudget, nullBudget)`, so the
    full loop advances from `LoopHead (LoopFileState l entry H₀) ... 0` to
    `LoopHead (LoopFileState l entry H₀) ... 32000` in launch-uniform budget
    `tokLoopCost l regularBudget nullBudget 32000`. -/

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine

open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng Musl.Stdio

/-- Launch-uniform budget of one complete iteration (Stages 1–5) of the
    tokenizer record loop. -/
noncomputable def tokRecordCost (l : Launch) (regularBudget nullBudget : Nat) : Nat :=
  nulStoreCost l + pieceReadCost l regularBudget nullBudget + pieceMallocCost l +
    lengthReadCost l regularBudget + scoreReadCost l regularBudget nullBudget

/-- Launch-uniform budget of `n` iterations of the tokenizer record loop. -/
noncomputable def tokLoopCost (l : Launch) (regularBudget nullBudget n : Nat) : Nat :=
  n * tokRecordCost l regularBudget nullBudget

/-- **One complete iteration (Stages 1–5)** of the `build_tokenizer` record loop
    from `LoopHead (LoopFileState l entry H₀) ... i` (`i < 32000`) to
    `LoopHead (LoopFileState l entry H₀) ... (i + 1)`. -/
theorem recordStep {regularBudget nullBudget l entry H₀ ds i J fp b}
    (cut : CutState l .tokenizer entry H₀)
    (seam : LoopReadSeam regularBudget nullBudget l entry H₀)
    (head : LoopHead (LoopFileState l entry H₀) (TokFrame l entry H₀) l entry ds i J fp)
    (lt : i < 32000)
    (next : ∀ {ds' J'},
      LoopHead (LoopFileState l entry H₀) (TokFrame l entry H₀) l entry ds' (i + 1) J' fp →
      TokCont l entry ds' (atPrefix l ds') b) :
    TokCont l entry ds (atPrefix l ds) (b + tokRecordCost l regularBudget nullBudget) := by
  have step1 := scoreReadStage cut seam head lt
    (b := b + nulStoreCost l + pieceReadCost l regularBudget nullBudget +
      pieceMallocCost l + lengthReadCost l regularBudget)
    (fun scorePhase =>
      lengthReadStage cut seam scorePhase
        (b := b + nulStoreCost l + pieceReadCost l regularBudget nullBudget + pieceMallocCost l)
        (fun lengthPhase =>
          pieceMallocStage cut lengthPhase
            (b := b + nulStoreCost l + pieceReadCost l regularBudget nullBudget)
            (fun mallocPhase =>
              pieceReadStage cut seam mallocPhase
                (b := b + nulStoreCost l)
                (fun piecePhase =>
                  nulStoreStage cut piecePhase next))))
  exact indexedToCutWeaken step1 (by unfold tokRecordCost; omega)

/-- Inductive loop suffix from any index `i ≤ 32000` to the terminal loop head
    at record `32000` (block 20, `0x4044d3`, ready for `fclose`). -/
theorem tokLoopWalkFrom {regularBudget nullBudget l entry H₀ fp b}
    (cut : CutState l .tokenizer entry H₀)
    (seam : LoopReadSeam regularBudget nullBudget l entry H₀)
    (finish : ∀ {ds' J'},
      LoopHead (LoopFileState l entry H₀) (TokFrame l entry H₀) l entry ds' 32000 J' fp →
      TokCont l entry ds' (atPrefix l ds') b) :
    ∀ (rem : Nat) {ds i J}, i + rem = 32000 →
      LoopHead (LoopFileState l entry H₀) (TokFrame l entry H₀) l entry ds i J fp →
      TokCont l entry ds (atPrefix l ds) (b + tokLoopCost l regularBudget nullBudget rem)
  | 0, ds, i, J, hEq, head => by
      obtain rfl : i = 32000 := by omega
      exact indexedToCutWeaken (finish head) (by unfold tokLoopCost; omega)
  | rem + 1, ds, i, J, hEq, head => by
      have lt : i < 32000 := by omega
      have hNext : i + 1 + rem = 32000 := by omega
      have stepped := recordStep cut seam head lt
        (b := b + tokLoopCost l regularBudget nullBudget rem)
        (fun head' => tokLoopWalkFrom cut seam finish rem hNext head')
      exact indexedToCutWeaken stepped (by
        unfold tokLoopCost
        have : (rem + 1) * tokRecordCost l regularBudget nullBudget =
            rem * tokRecordCost l regularBudget nullBudget + tokRecordCost l regularBudget nullBudget := by
          rw [Nat.add_mul, Nat.one_mul]
        omega)

/-- **Full 32,000-record tokenizer loop (`tokLoopWalk`).** Advances from
    `LoopHead (LoopFileState l entry H₀)` at record `0` (block 12, `0x404440`)
    to `LoopHead (LoopFileState l entry H₀)` at record `32000` (block 20,
    `0x4044d3`), with launch-uniform cost `tokLoopCost l regularBudget nullBudget 32000`. -/
theorem tokLoopWalk {regularBudget nullBudget l entry H₀ ds J fp b}
    (cut : CutState l .tokenizer entry H₀)
    (seam : LoopReadSeam regularBudget nullBudget l entry H₀)
    (head : LoopHead (LoopFileState l entry H₀) (TokFrame l entry H₀) l entry ds 0 J fp)
    (finish : ∀ {ds' J'},
      LoopHead (LoopFileState l entry H₀) (TokFrame l entry H₀) l entry ds' 32000 J' fp →
      TokCont l entry ds' (atPrefix l ds') b) :
    TokCont l entry ds (atPrefix l ds) (b + tokLoopCost l regularBudget nullBudget 32000) :=
  tokLoopWalkFrom cut seam finish 32000 (by omega) head

end ProvableZdr.Llama2c.BuildTokenizer.Machine
