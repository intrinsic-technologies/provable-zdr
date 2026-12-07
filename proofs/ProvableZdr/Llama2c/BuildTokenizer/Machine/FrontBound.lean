import ProvableZdr.Llama2c.BuildTokenizer.Machine.PieceRules
import ProvableZdr.Llama2c.MapWeights.ReceiptBound
import ProvableZdr.Llama2c.CallLegs.OrdinaryTravel

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine
open LinuxUser LinuxUserProofs Composition Concrete CallLegs Mallocng Llama2c.Main.BuildTokenizerSampler
open Llama2c.MapWeights

/-- The page allowance for every receipt history on the actual prefix, after
    the first j requests of the tokenizer. -/
abbrev FrontBound (l : Launch) (ds : List Decision) (j : Nat) : Prop :=
  PageAllowance l ds ((frontPrefix j).reverse.map Budget.need).sum

theorem FrontBound.entry {l ds}
    (before : ∀ J ns k, Receipts l ds J ns k →
      J.dataPages ≤ (throughState.reverse.map Budget.need).sum) : FrontBound l ds 0 := by
  simpa only [FrontBound,frontPrefix,List.take_zero,List.append_nil,PageAllowance] using before

/-- Ordinary instructions and their scheduler/timer decisions carry the
    entry census through the prologue to the first public malloc. -/
theorem FrontBound.ordinary {l ds turns j} (h : FrontBound l ds j)
    (closed : OrdinaryTravel.OutsideHeap l ds) (ordinary : OrdinaryTravel.NoEntry l ds (ds ++ turns)) :
    FrontBound l (ds ++ turns) j :=
  PageAllowance.travel h (OrdinaryTravel.noReturn ordinary closed.noCrossing)

/-- A physically paid allocation advances the universal allowance once.
    Scheduler aliases with the same caller are already included in pays. -/
theorem FrontBound.paid {l ds finish j} (initial : FrontBound l ds j) (lt : j < 3)
    (pays : MapperPops l ds finish [Build.frontRequest j]) : FrontBound l finish (j+1) := by
  unfold FrontBound
  rw [frontNext j lt,List.map_cons,List.sum_cons,Nat.add_comm]
  simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] using pays.allowance initial

theorem frontFits {j : Nat} (lt : j < 3) :
    3 + ((frontPrefix j).reverse.map Budget.need).sum + needPages (Build.frontRequest j) ≤ 5368709120/4096 := by
  have cases_ : j=0 ∨ j=1 ∨ j=2 := by omega
  rcases cases_ with rfl|rfl|rfl <;> decide +kernel

end ProvableZdr.Llama2c.BuildTokenizer.Machine
