import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.ReceiptGap

namespace ProvableZdr.Llama2c.Composition.CallLegs

open LinuxUser Spec Concrete ProvableZdr.Llama2c.Main.BuildTokenizerSampler

/-- Receipts in entry order on a half-open interval of the physical decision prefix.
    An outer call may pop after an inner receipt, so all returns are bounded by the
    row's common endpoint. The decision immediately after each entry is accounted once. -/
inductive WalkReceipts (l : Launch) (finish : List Decision) :
    List Decision → List Decision → Prop where
  | gap {a b} (path : a <+: b)
      (empty : ∀ e, a <+: e → e <+: b → e.length < b.length → ¬ publicAt l e) :
      WalkReceipts l finish a b
  | call {e seen request} (d : Decision) (receipt : ReturnedCall l e seen request)
      (byEnd : seen <+: finish)
      (ret : (Machine.ThreadContext.capture (atPrefix l seen)).RIP =
        X86Proofs.memLoad (atPrefix l e).external (reg (atPrefix l e) .rsp) 64) :
      WalkReceipts l finish e (e ++ [d])
  | append {a b c} (left : WalkReceipts l finish a b) (right : WalkReceipts l finish b c) :
      WalkReceipts l finish a c

theorem WalkReceipts.prefix {l finish a b} (w : WalkReceipts l finish a b) : a <+: b := by
  induction w with
  | gap path _ => exact path
  | call => exact ⟨_, rfl⟩
  | append _ _ left right => exact left.trans right

theorem WalkReceipts.extendFinish {l finish later a b} (w : WalkReceipts l finish a b)
    (extends_ : finish <+: later) : WalkReceipts l later a b := by
  induction w with
  | gap path empty => exact .gap path empty
  | call d r h ret => exact .call d r (h.trans extends_) ret
  | append _ _ left right => exact .append left right

theorem WalkReceipts.cover {l finish a b} (w : WalkReceipts l finish a b) {e}
    (start : a <+: e) (ending : e <+: b) (strict : e.length < b.length) (pub : publicAt l e) :
    ∃ seen, e <+: seen ∧ seen <+: finish ∧ poppedAt l e seen := by
  induction w with
  | gap _ empty => exact (empty e start ending strict pub).elim
  | @call entry seen request d receipt byEnd ret =>
    have length := start.length_le
    simp only [List.length_append, List.length_cons, List.length_nil] at strict
    obtain rfl := start.eq_of_length_le (by omega)
    obtain ⟨tail, _, path⟩ := receipt.interval
    exact ⟨seen, ⟨tail, path.symm⟩, byEnd, receipt.popped, ret⟩
  | @append first mid last left right ihl ihr =>
    by_cases earlier : e.length < mid.length
    · exact ihl start (List.prefix_of_prefix_length_le ending right.prefix (by omega)) earlier
    · exact ihr (List.prefix_of_prefix_length_le right.prefix ending (by omega)) ending strict

/-- Extend the caller's closed prefix across all entries of a normally returned row. -/
theorem WalkReceipts.closed {l a b} (w : WalkReceipts l b a b) (prior : heapCallsClosed l a) :
    heapCallsClosed l b := by
  intro e ending strict pub
  by_cases earlier : e.length < a.length
  · obtain ⟨seen, left, right, popped⟩ :=
      prior e (List.prefix_of_prefix_length_le ending w.prefix (by omega)) earlier pub
    exact ⟨seen, left, right.trans w.prefix, popped⟩
  exact w.cover (List.prefix_of_prefix_length_le w.prefix ending (by omega)) ending strict pub

end ProvableZdr.Llama2c.Composition.CallLegs
