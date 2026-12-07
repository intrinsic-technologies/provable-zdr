import ProvableZdr.Llama2c.Launch.HeapCarry

namespace ProvableZdr.Llama2c.Composition.CallLegs.OrdinaryTravel

open X86Proofs LinuxUser LinuxUserProofs ProvableZdr.Spec Concrete

/-- The public entry test used by the receipt itself, on the physical PC. -/
def HeapEntry (l : Launch) (ds : List Decision) : Prop :=
  ∃ pc n, AtPC l (atPrefix l ds) pc ∧ publicRequest (atPrefix l ds) pc = some n

/-- Every source PC in the interval is outside malloc, calloc and free entry. -/
def NoEntry (l : Launch) (before after_ : List Decision) : Prop :=
  ∀ ds, before <+: ds → ds <+: after_ → ds.length < after_.length → ¬HeapEntry l ds

/-- The first-return test from the native receipt has already succeeded at a
    prefix by the given cut. Only the caller's stack pointer and PC enter it. -/
def SeenReturn (l : Launch) (entry cut : List Decision) : Prop :=
  ∃ seen, entry <+: seen ∧ seen <+: cut ∧
    reg (atPrefix l seen) .rsp = reg (atPrefix l entry) .rsp + 8 ∧
    (Machine.ThreadContext.capture (atPrefix l seen)).RIP =
      memLoad (atPrefix l entry).external (reg (atPrefix l entry) .rsp) 64

/-- At a cut outside public heap invocations, every earlier entry has passed
    its caller on this very execution. -/
def OutsideHeap (l : Launch) (cut : List Decision) : Prop :=
  ∀ entry, entry <+: cut → entry.length < cut.length → HeapEntry l entry → SeenReturn l entry cut

theorem outsideAtStart (l : Launch) : OutsideHeap l [] := by
  intro entry _ lt
  simp at lt

theorem SeenReturn.later {l entry a b} (seen : SeenReturn l entry a) (ab : a <+: b) : SeenReturn l entry b := by
  obtain ⟨stop, afterEntry, inside, match_⟩ := seen
  exact ⟨stop, afterEntry, inside.trans ab, match_⟩

/-- No receipt can finish for the first time strictly after an observed return. -/
theorem SeenReturn.excludes {l entry cut stop n} (seen : SeenReturn l entry cut)
    (sub : cut <+: stop) (strict : cut.length < stop.length) : ¬ReturnedCall l entry stop n := by
  rintro call
  obtain ⟨_, ⟨mid, rfl⟩, atCut, sp, rip⟩ := seen
  obtain ⟨rest, eq⟩ := atCut.trans sub
  have ne : rest ≠ [] := by
    intro empty
    rw [empty, List.append_nil] at eq
    exact (Nat.not_lt.mpr atCut.length_le) (eq.symm ▸ strict)
  exact call.first mid rest eq.symm ne ⟨sp, rip⟩

/-- For ordinary instructions inside an enclosing heap call, an unreturned
    caller can instead be excluded at the possible endpoints. The test uses
    the same saved word as the public receipt. -/
def AvoidsCaller (l : Launch) (entry before after_ : List Decision) : Prop :=
  ∀ stop, before <+: stop → stop <+: after_ → before.length < stop.length →
    reg (atPrefix l stop) .rsp = reg (atPrefix l entry) .rsp + 8 →
    ∀ pc : BitVec 64, Word (atPrefix l entry) (reg (atPrefix l entry) .rsp) 8 pc.toNat →
      ¬ AtPC l (atPrefix l stop) pc

def NoHeapCrossing (l : Launch) (before after_ : List Decision) : Prop :=
  ∀ entry, entry <+: before → entry.length < before.length → HeapEntry l entry →
    SeenReturn l entry before ∨ AvoidsCaller l entry before after_

theorem OutsideHeap.noCrossing {l a b} (outside : OutsideHeap l a) : NoHeapCrossing l a b :=
  fun entry earlier lt atHeap => .inl (outside entry earlier lt atHeap)

theorem OutsideHeap.travel {l before after_} (outside : OutsideHeap l before) (span : before <+: after_)
    (ordinary : NoEntry l before after_) : OutsideHeap l after_ := by
  intro entry sub strict atHeap
  by_cases old : entry.length < before.length
  · exact (outside entry (List.prefix_of_prefix_length_le sub span (Nat.le_of_lt old)) old atHeap).later span
  · exact (ordinary entry (List.prefix_of_prefix_length_le span sub (Nat.le_of_not_gt old)) sub strict atHeap).elim

/-- A non-heap interval cannot finish an older accounted call or manufacture
    a new call. This works across a suffix of any reachable decision prefix. -/
theorem noReturn {l before turns} (ordinary : NoEntry l before (before ++ turns))
    (crossing : NoHeapCrossing l before (before ++ turns)) : NoReturn l before turns := by
  intro entry stop rest ends longer n call
  have startEnd : before <+: before ++ turns := ⟨turns, rfl⟩
  have stopEnd : stop <+: before ++ turns := ⟨rest, ends.symm⟩
  have startStop := List.prefix_of_prefix_length_le startEnd stopEnd (Nat.le_of_lt longer)
  obtain ⟨extra, nonempty, ext⟩ := call.interval
  have entryStop : entry <+: stop := ⟨extra, ext.symm⟩
  have entryEnd := entryStop.trans stopEnd
  have atHeap : HeapEntry l entry := by
    obtain ⟨pc, atPc, request⟩ := call.entry
    exact ⟨pc, n, atPc, request⟩
  by_cases old : entry.length < before.length
  · rcases crossing entry (List.prefix_of_prefix_length_le entryEnd startEnd (Nat.le_of_lt old)) old atHeap with seen | apart
    · exact seen.excludes startStop longer call
    · obtain ⟨pc, word, dst⟩ := call.caller
      exact apart stop startStop stopEnd longer call.popped pc word dst
  · have positive := List.length_pos_iff.mpr nonempty
    have strict : entry.length < stop.length := by rw [ext, List.length_append]; omega
    exact ordinary entry (List.prefix_of_prefix_length_le startEnd entryEnd (Nat.le_of_not_gt old)) entryEnd
      (Nat.lt_of_lt_of_le strict stopEnd.length_le) atHeap

/-- The full trace consumes the interval. Every decision in it is productive
    in the frozen model, and its physical source PC lies outside the public heap entries. -/
structure OrdinaryRun (l : Launch) (before turns : List Decision) : Prop where
  exhausted : (Ladder.trace P l.initial (before ++ turns)).ending = .exhausted
  step : ∀ front d back, turns = front ++ d :: back →
    let s := atPrefix l (before ++ front)
    Ladder.productive [d] = 1 ∧ publicRequest s (Machine.ThreadContext.capture s).RIP = none

theorem OrdinaryRun.noEntry {l before turns} (run : OrdinaryRun l before turns) :
    NoEntry l before (before ++ turns) := by
  rintro ds ⟨front, rfl⟩ ⟨rest, eq⟩ strict ⟨pc, _, at_, req⟩
  have parts : turns = front ++ rest := List.append_cancel_left (by simpa only [List.append_assoc] using eq.symm)
  cases rest with
  | nil => simp [parts] at strict
  | cons d back =>
    have absent := (run.step front d back parts).2
    rw [at_.rip] at absent
    rw [req] at absent
    contradiction

/-- Travel retains the same heap, fixed requests and encoding count. -/
theorem receipts {l before turns H fixed k} (paid : Receipts l before H fixed k)
    (run : OrdinaryRun l before turns) (crossing : NoHeapCrossing l before (before ++ turns)) :
    Receipts l (before ++ turns) H fixed k := paid.travel turns (noReturn run.noEntry crossing)

theorem receiptsOutside {l before turns H fixed k} (paid : Receipts l before H fixed k)
    (run : OrdinaryRun l before turns) (outside : OutsideHeap l before) :
    Receipts l (before ++ turns) H fixed k ∧ OutsideHeap l (before ++ turns) :=
  ⟨receipts paid run outside.noCrossing, outside.travel ⟨turns, rfl⟩ run.noEntry⟩

end ProvableZdr.Llama2c.Composition.CallLegs.OrdinaryTravel
