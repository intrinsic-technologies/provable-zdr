import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.SiteFacts

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler
open LinuxUser LinuxUserProofs Composition Concrete Mallocng

private theorem shortenGap {l before front more} (gap : NoReturn l before (front++more)) :
    NoReturn l before front := by
  intro entry stop rest ending later n
  apply gap entry stop (rest++more) _ later n
  rw [←List.append_assoc,ending,List.append_assoc]

private theorem paidBeforeGap {l before turns entry stop n J fixed k}
    (returned : ReturnedCall l entry stop n) (paid : Receipts l stop J fixed k)
    (gap : NoReturn l before turns) (endEq : before++turns=stop) :
    Receipts l before J fixed k := by
  cases turns with
  | nil =>
    rw [List.append_nil] at endEq
    exact endEq.symm ▸ paid
  | cons d tail =>
    exact (gap entry stop [] (by simpa only [List.append_nil] using endEq)
      (by rw [←endEq]; simp) n returned).elim

/-- Moving back over an interval without a public return leaves the entire
receipt history available, with the same heap and both request counters. -/
theorem receiptsBeforeGap {l before turns H fixed k}
    (history : Receipts l (before++turns) H fixed k) (gap : NoReturn l before turns) :
    Receipts l before H fixed k := by
  generalize endEq : before++turns = ending at history
  induction history generalizing before turns with
  | start =>
    have nil := (List.append_eq_nil_iff.mp endEq).1
    subst before; exact .start
  | @travel ds H fixed k prior t empty ih =>
    by_cases first : before.length ≤ ds.length
    · have pre := List.prefix_of_prefix_length_le
        (show before <+: ds++t from ⟨turns,endEq⟩) (List.prefix_append ds t) first
      obtain ⟨a,rfl⟩ := pre
      have eq : turns=a++t := List.append_cancel_left (by simpa only [List.append_assoc] using endEq)
      subst turns
      exact ih (shortenGap gap) rfl
    · have pre := List.prefix_of_prefix_length_le (List.prefix_append ds t)
        (show before <+: ds++t from ⟨turns,endEq⟩) (by omega)
      obtain ⟨a,rfl⟩ := pre
      have eq : a++turns=t := List.append_cancel_left (by simpa only [List.append_assoc] using endEq)
      subst t
      exact .travel prior a (shortenGap empty)
  | fixed prior returned old new paid _ =>
    exact paidBeforeGap returned (.fixed prior returned old new paid) gap endEq
  | encode prior returned old new paid _ =>
    exact paidBeforeGap returned (.encode prior returned old new paid) gap endEq
  | free prior returned old new paid _ =>
    exact paidBeforeGap returned (.free prior returned old new paid) gap endEq

/-- B4 may give its page inequality once, when the tokenizer returns. It
applies to every account at the later sampler malloc, even when histories
classify a 57-byte allocation differently. -/
theorem samplerBoundAfterGap {l before turns} (gap : NoReturn l before turns)
    (pagesB4 : ∀ J fixed k, Receipts l before J fixed k → J.dataPages ≤ beforeSamplerPages) :
    SamplerHistoryBound l (before++turns) := by
  intro J recorded
  obtain ⟨fixed,k,history⟩ := recorded.history
  exact pagesB4 J fixed k (receiptsBeforeGap history gap)

theorem ReceiptPagesAt.afterGap {l ds turns cap} (bound : ReceiptPagesAt l ds cap)
    (gap : NoReturn l ds turns) : ReceiptPagesAt l (ds ++ turns) cap :=
  fun J ns k h => bound J ns k (receiptsBeforeGap h gap)

/-- At the first physical return every receipt has a last allocator charge.
    This also covers competing entries opened by a timer at the wrapper. -/
theorem receiptPagesAtReturn {l start finish bytes cap}
    (paid : ReturnedCall l start finish (some bytes))
    (entries : ∀ e n, ReturnedCall l e finish n → n = some bytes ∧ ReceiptPagesAt l e cap) :
    ReceiptPagesAt l finish (cap + Budget.need bytes) := by
  intro J ns k h
  generalize stopEq : finish = ending at h
  induction h with
  | start =>
    obtain ⟨turns, ne, endEq⟩ := paid.interval
    exact (ne (List.append_eq_nil_iff.mp (endEq.symm.trans stopEq)).2).elim
  | @travel ds H ns k prev turns gap ih =>
    cases turns with
    | nil => exact ih (by simpa using stopEq)
    | cons d tail =>
      exact (gap start finish [] (by simpa using stopEq.symm) (by rw [stopEq]; simp) _ paid).elim
  | fixed prev ret _ _ charge _ =>
    subst finish
    obtain ⟨eq, bound⟩ := entries _ _ ret
    cases eq
    exact Nat.le_trans charge.1 (Nat.add_le_add_right (bound _ _ _ prev) _)
  | encode prev ret _ _ charge _ =>
    subst finish
    obtain ⟨eq, bound⟩ := entries _ _ ret
    cases eq
    exact Nat.le_trans charge.1 (Nat.add_le_add_right (bound _ _ _ prev) _)
  | free prev ret _ _ _ _ =>
    subst finish
    exact nomatch (entries _ _ ret).1

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler
