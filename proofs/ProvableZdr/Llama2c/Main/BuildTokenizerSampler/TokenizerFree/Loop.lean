import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.TokenizerFree.Sorted

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler.TokenizerFree
open X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Composition.Concrete Composition.CallLegs Mallocng Llama2c.BuildTokenizer Cleanup

def tableCost (l : Launch) (n : Nat) :=
  (sortedCost l n+freeCost l n+ordinaryCost l 4)+freeCost l n+ordinaryCost l 4

def pieceCost (l : Launch) (n : Nat) := freeCost l n+ordinaryCost l 4+ordinaryCost l 2

private theorem tables {l row p x I t idx H n v m}
    (cut : CutState l .freeTokenizer row I) (ready : Free.Ready (plan l row I t idx))
    (limit : CallsBudgetAt Img.image "free" (freeSpec replyRule) 0 n)
    (regs : Free.RegsAt (plan l row I t idx) v) (data_ : Free.State (plan l row I t idx) 32000 m H)
    (at_ : AtCursor l row p H (Free.block 4 Img.Fn.free_tokenizer.b4 v m sortedReturn.frames) x) :
    RowSuffix l .freeTokenizer (atPrefix l row) (tableCost l n) p x := by
  apply inner .vocab cut ready limit rfl regs data_ (by intro h; contradiction) at_
  intro pv y w k J afterVocab bank live _
  apply inner .scores cut ready limit rfl bank live (by intro h; contradiction) afterVocab
  intro ps z w' k' J' afterScores regs' live' _
  exact sorted cut ready limit regs' live' afterScores

/-- The guard reads the count again after every first RET. Under the frozen
vocabulary bound, iteration 31,999 falls through to the two table frees. -/
theorem pieces {l row I t idx n} (cut : CutState l .freeTokenizer row I)
    (ready : Free.Ready (plan l row I t idx))
    (limit : CallsBudgetAt Img.image "free" (freeSpec replyRule) 0 n)
    (left : Nat) {p x H i v m} (more : i<32000) (size : i+left=32000)
    (bank : Free.RegsAt (plan l row I t idx) v) (live : Free.State (plan l row I t idx) i m H)
    (index : word v 3=BitVec.ofNat 64 i)
    (at_ : AtCursor l row p H (Free.block 2 Img.Fn.free_tokenizer.b2 v m sortedReturn.frames) x) :
    RowSuffix l .freeTokenizer (atPrefix l row) (tableCost l n+left*pieceCost l n) p x := by
  induction left generalizing p x H i v m with
  | zero => omega
  | succ k ih =>
    let b := tableCost l n+k*pieceCost l n
    apply RowSuffix.weaken (inner (b:=b+ordinaryCost l 2) .piece cut ready limit more bank live
      (fun _ => index) at_ ?_) (by dsimp [b,pieceCost]; rw [Nat.succ_mul]; omega)
    intro pb y w store J atGuard regs kept next
    obtain ⟨rd,val⟩ := kept.guard regs
    obtain ⟨v',branch,held⟩ := Free.again sortedReturn.frames rd val (next rfl) (by omega)
    have regs' := regs.ofKept (fun j hj => held j (by intro h; apply hj; simp_all))
    have pos : word v' 3=BitVec.ofNat 64 (i+1) := (congrArg (Value.get 64) (held.get 3 (by decide) (by decide))).trans (next rfl)
    by_cases more' : i+1<32000
    · rw [ite_eq_left more'] at branch
      apply blockSpan (bound:=2) cut.closed rfl branch (by decide) _ pb y atGuard
      intro p' z atNext
      exact ih more' (by omega) regs' kept pos atNext
    · rw [ite_eq_right more'] at branch
      apply blockSpan (bound:=2) cut.closed rfl branch (by decide) _ pb y atGuard
      intro p' z atTables
      have end_ : i+1=32000 := by omega
      exact (tables cut ready limit regs' (end_ ▸ kept) atTables).weaken (Nat.le_add_right _ _)

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler.TokenizerFree
