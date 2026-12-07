import ProvableZdr.Llama2c.Main.BuildTransformer.Store
import ProvableZdr.Llama2c.CallLegs.RowFrame

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler.TokenizerFree
open X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Composition.Concrete Composition.CallLegs Mallocng

/-- Between heap calls, receipts and their budgets advance on the physical
decision prefix even while user instructions write the tokenizer stack.
The next call supplies its own heap invariant for the resulting store. -/
structure History (l : Launch) (row now : List Decision) (H : HeapState) : Prop where
  heapBase : H.dataBase=(firstHeap l).dataBase
  paid : ∃ fixed k, Receipts l now H fixed k
  walk : WalkReceipts l now row now
  budget : BudgetAt l .freeTokenizer H

theorem History.ofHeap {l row now H} (heap : HeapAt l now H) (walk : WalkReceipts l now row now)
    (budget : BudgetAt l .freeTokenizer H) : History l row now H := ⟨heap.base,heap.history,walk,budget⟩

theorem History.heap {l row now H} (h : History l row now H) (inv : HeapInv (heapEnv l) (atPrefix l now).external H) :
    HeapAt l now H := ⟨inv,h.heapBase,h.paid⟩

theorem History.start {l row H} (cut : CutState l .freeTokenizer row H) : History l row row H := by
  apply History.ofHeap cut.heap _ cut.budget
  exact .gap (List.prefix_refl _) (fun _ left right lt => (Nat.not_lt_of_ge left.length_le lt).elim)

theorem History.advance {l row p H d y} (h : History l row p H)
    (closed : heapCallsClosed l row) (ex : (Ladder.trace P l.initial p).ending=.exhausted)
    (go : Engine.step P (atPrefix l p) d=.next y [])
    (away : publicRequest (atPrefix l p) (atPrefix l p).RIP=none) : History l row (p++[d]) H := by
  have gap : OutsidePrefix l p [d] := by
    apply (OutsidePrefix.next (turns:=[]) (d:=d) (t:=y) (OutsidePrefix.start ex) _ _).1
    · simpa only [List.append_nil] using go
    · simpa only [List.append_nil] using away
  have prefix_ : p <+: p++[d] := ⟨_,rfl⟩
  obtain ⟨fixed,k,paid⟩ := h.paid
  exact ⟨h.heapBase,⟨fixed,k,paid.travel [d] (OrdinaryTravel.noReturn gap.noEntry (OrdinaryTravel.OutsideHeap.noCrossing (h.walk.closed closed)))⟩,
    (h.walk.extendFinish prefix_).append (.gap prefix_ gap.noEntry),h.budget⟩

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler.TokenizerFree
