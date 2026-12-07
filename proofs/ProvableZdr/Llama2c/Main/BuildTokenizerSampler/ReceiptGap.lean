import ProvableZdr.Llama2c.Launch.HeapCarry

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler
open X86Proofs LinuxUser LinuxUserProofs Spec Composition Concrete

/-- The two physical tests used by the heap ledger to recognize the caller's RET. -/
def poppedAt (l : Launch) (entry stop : List Decision) : Prop :=
  reg (atPrefix l stop) .rsp = reg (atPrefix l entry) .rsp + 8 ∧
  (Machine.ThreadContext.capture (atPrefix l stop)).RIP =
    memLoad (atPrefix l entry).external (reg (atPrefix l entry) .rsp) 64

def publicAt (l : Launch) (ds : List Decision) : Prop :=
  ∃ pc n, AtPC l (atPrefix l ds) pc ∧ publicRequest (atPrefix l ds) pc = some n

/-- The builder or malloc has returned to main. Every earlier public allocation
has already passed a matching caller return on this very prefix. -/
def heapCallsClosed (l : Launch) (base : List Decision) : Prop :=
  ∀ entry, entry <+: base → entry.length < base.length → publicAt l entry →
    ∃ seen, entry <+: seen ∧ seen <+: base ∧ poppedAt l entry seen

private theorem beforeFirst {l entry stop n} (h : ReturnedCall l entry stop n) {seen}
    (left : entry <+: seen) (right : seen <+: stop) (lt : seen.length < stop.length) :
    ¬ poppedAt l entry seen := by
  obtain ⟨mid, hm⟩ := left
  obtain ⟨rest, hr⟩ := right
  have nonempty : rest ≠ [] := by
    intro nil
    subst rest
    simp only [List.append_nil] at hr
    exact (Nat.ne_of_lt lt) (congrArg List.length hr)
  rw [←hm] at hr ⊢
  exact h.first mid rest hr.symm nonempty

/-- A receipt cannot finish on this main path. Calls begun before it have
already returned. For a call beginning on the path, only registers and the
physical return slot on prefixes of this same path need to be inspected. -/
theorem noReturnOfMain {l base turns} (closed : heapCallsClosed l base)
    (localCalls : ∀ entry stop, base <+: entry → entry <+: stop → stop <+: base ++ turns →
      entry.length < stop.length → publicAt l entry →
      reg (atPrefix l stop) .rsp ≠ reg (atPrefix l entry) .rsp + 8) :
    NoReturn l base turns := by
  intro entry stop rest ending advanced n returned
  have stopLe : stop <+: base ++ turns := ⟨rest,ending.symm⟩
  obtain ⟨tail,ne,ht⟩ := returned.interval
  have entryLe : entry <+: stop := ⟨tail,ht.symm⟩
  obtain ⟨pc,at_,req⟩ := returned.entry
  have pub : publicAt l entry := ⟨pc,n,at_,req⟩
  have entryEnd := entryLe.trans stopLe
  have baseEnd := List.prefix_append base turns
  by_cases early : entry.length < base.length
  · obtain ⟨seen,seenLt,seenBase,popped⟩ := closed entry
      (List.prefix_of_prefix_length_le entryEnd baseEnd (by omega)) early pub
    have baseStop := List.prefix_of_prefix_length_le baseEnd stopLe (by omega)
    exact beforeFirst returned seenLt (seenBase.trans baseStop) (by have := seenBase.length_le; omega) popped
  · have strict : entry.length < stop.length := by
      cases tail with
      | nil => exact (ne rfl).elim
      | cons d ds => simp [ht]
    exact localCalls entry stop (List.prefix_of_prefix_length_le baseEnd entryEnd (by omega))
      entryLe stopLe strict pub returned.popped

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler
