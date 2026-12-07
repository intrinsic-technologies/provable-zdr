import ProvableZdr.Llama2c.CallLegs.RowFrame

namespace ProvableZdr.Llama2c.Composition.CallLegs
open X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.Platform LinuxUserProofs.VM Concrete Spec
open ProvableZdr.Llama2c.Main.BuildTokenizerSampler

structure HeapEntryKey where
  entry : List Decision
  request : Option Nat
  caller : BitVec 64

/-- The current prefix is still inside this call. The first-pop exclusion is
    half-open so the same witness is usable at the successor of RET. -/
structure OpenHeapCall (l : Launch) (k : HeapEntryKey) (now : List Decision) : Prop where
  span : k.entry <+: now
  admitted : ∃ pc, AtPC l (atPrefix l k.entry) pc ∧ publicRequest (atPrefix l k.entry) pc = some k.request
  word : Word (atPrefix l k.entry) (reg (atPrefix l k.entry) .rsp) 8 k.caller.toNat
  first : ∀ e, k.entry <+: e → e <+: now → e.length < now.length → ¬ poppedAt l k.entry e

theorem OpenHeapCall.start {l k} (admitted : ∃ pc, AtPC l (atPrefix l k.entry) pc ∧
    publicRequest (atPrefix l k.entry) pc = some k.request)
    (word : Word (atPrefix l k.entry) (reg (atPrefix l k.entry) .rsp) 8 k.caller.toNat) :
    OpenHeapCall l k k.entry :=
  ⟨List.prefix_refl _, admitted, word, fun _ h _ lt => (Nat.not_lt_of_ge h.length_le lt).elim⟩

theorem OpenHeapCall.step {l k now} (h : OpenHeapCall l k now) (d : Decision)
    (inside : ¬ poppedAt l k.entry now) : OpenHeapCall l k (now ++ [d]) := by
  refine ⟨h.span.trans ⟨[d], rfl⟩, h.admitted, h.word, ?_⟩
  intro e after_ sub lt
  simp only [List.length_append, List.length_singleton] at lt
  have le := List.prefix_of_prefix_length_le sub (show now <+: now ++ [d] from ⟨_, rfl⟩) (by omega)
  by_cases eqn : e.length = now.length
  · obtain rfl := le.eq_of_length_le (by omega)
    exact inside
  exact h.first e after_ le (by omega)

theorem OpenHeapCall.close {l k now} (h : OpenHeapCall l k now)
    (later : k.entry.length < now.length) (ex : (Ladder.trace P l.initial now).ending = .exhausted)
    (pc : AtPC l (atPrefix l now) k.caller) (pop : poppedAt l k.entry now) :
    ReturnedCall l k.entry now k.request := by
  obtain ⟨turns, eqn⟩ := h.span
  refine ⟨⟨turns, ?_, eqn.symm⟩, ex, ?_, h.admitted, ⟨_, h.word, pc⟩, pop.1⟩
  · rintro rfl
    simp [←eqn] at later
  intro mid rest end_ ne
  apply h.first _ ⟨_, rfl⟩ ⟨_, end_.symm⟩
  rw [end_]
  simp only [List.length_append]
  exact Nat.lt_add_of_pos_right (List.length_pos_iff.mpr ne)

/-- A log indexed by the LIFO stack of still-open public entries. A push
    consumes the entry decision; a pop seals its receipt at the current prefix. -/
inductive RowReceiptLog (l : Launch) (start : List Decision) :
    List Decision → List HeapEntryKey → Prop where
  | nil : RowReceiptLog l start start []
  | gap {a b keys} (old : RowReceiptLog l start a keys) (path : a <+: b)
      (ordinary : OrdinaryTravel.NoEntry l a b) : RowReceiptLog l start b keys
  | push {k keys} (old : RowReceiptLog l start k.entry keys) (d : Decision) :
      RowReceiptLog l start (k.entry ++ [d]) (k :: keys)
  | pop {a k keys} (old : RowReceiptLog l start a (k :: keys))
      (call : ReturnedCall l k.entry a k.request) (popped : poppedAt l k.entry a) :
      RowReceiptLog l start a keys

private theorem RowReceiptLog.cover {l start now keys finish} (log : RowReceiptLog l start now keys)
    (end_ : now <+: finish) (resolve : ∀ k ∈ keys, ∃ seen, ReturnedCall l k.entry seen k.request ∧
      seen <+: finish ∧ poppedAt l k.entry seen) : WalkReceipts l finish start now := by
  induction log with
  | nil => exact .gap (List.prefix_refl _) (fun _ h _ lt => (Nat.not_lt_of_ge h.length_le lt).elim)
  | gap old path ordinary ih => exact .append (ih (path.trans end_) resolve) (.gap path ordinary)
  | @push k keys old d ih =>
    obtain ⟨seen, call, byEnd, popped⟩ := resolve k List.mem_cons_self
    exact .append (ih ((show k.entry <+: k.entry ++ [d] from ⟨_, rfl⟩).trans end_)
      (fun a mem => resolve a (List.mem_cons_of_mem _ mem))) (.call d call byEnd popped.2)
  | pop old call popped ih =>
    apply ih end_
    intro k member
    rcases List.mem_cons.mp member with rfl | tail
    · exact ⟨_, call, end_, popped⟩
    exact resolve k tail

theorem RowReceiptLog.receipts {l start finish} (log : RowReceiptLog l start finish []) :
    WalkReceipts l finish start finish := log.cover (List.prefix_refl _) (by simp)


/-- A pop advances the chronological heap ledger with the native charge. A
    nested call can use its own entry snapshot, independently of its parent.
    The parent's charge spans its full interval. To retain exact schedule indices
    for BudgetAt, use Receipts.fixed, Receipts.free or Receipts.encode on the
    chosen entry history; the log covers all nested entries. -/
theorem heapAtReturn {l a b request I J} (before : HeapAt l a I) (ret : ReturnedCall l a b request)
    (inv : Mallocng.HeapInv (heapEnv l) (atPrefix l b).external J) (base : J.dataBase = I.dataBase)
    (paid : Mallocng.Budget.CallCharge request (reg (atPrefix l b) .rax) I J) : HeapAt l b J := by
  obtain ⟨ns, k, hist⟩ := before.history
  refine ⟨inv, base.trans before.base, ?_⟩
  cases request with
  | none => exact ⟨_, _, hist.free ret before.inv inv paid⟩
  | some n => exact ⟨_, _, hist.fixed ret before.inv inv paid⟩

/-- For the tokenizer's 57-byte amortized account the same physical receipt
    increments the encoding count. -/
theorem heapAtEncodeReturn {l a b I J} (before : HeapAt l a I) (ret : ReturnedCall l a b (some 57))
    (inv : Mallocng.HeapInv (heapEnv l) (atPrefix l b).external J) (base : J.dataBase = I.dataBase)
    (paid : Mallocng.Budget.CallCharge (some 57) (reg (atPrefix l b) .rax) I J) : HeapAt l b J := by
  obtain ⟨ns, k, hist⟩ := before.history
  exact ⟨inv, base.trans before.base, _, _, hist.encode ret before.inv inv paid⟩

open X86Proofs.VM

/-- Strengthen a walk with a ghost invariant. The owner receives both agreeing
    VM states, including the actual user thread or kernel resumption at each
    task position, and can carry a stack of open receipts through either phase. -/
def RowWalk.track {l site entry img} {G : Image.Instrs engineMachine img}
    {I : List Decision → State img → Prop} (w : RowWalk l site entry G I)
    (ds : List Decision) (log : List Decision → State img → Prop)
    (advance : ∀ {p x y d}, I p x → log p x → ¬ RowStop l site entry x.machine →
      (Ladder.trace P l.initial (ds ++ p)).ending = .exhausted → atPrefix l (ds ++ p) = x.machine →
      (Ladder.trace P l.initial ((ds ++ p) ++ [d])).ending = .exhausted →
      atPrefix l ((ds ++ p) ++ [d]) = y.machine → Agrees G.lifting x → Agrees G.lifting y →
      (linuxUserVM img G.knows).step x d = .next y [] → PipeEffects l x.machine d y.machine →
      log (p ++ [d]) y) :
    RowWalk l site entry G (fun p x => I p x ∧ Agrees G.lifting x ∧
      (Ladder.trace P l.initial (ds ++ p)).ending = .exhausted ∧ atPrefix l (ds ++ p) = x.machine ∧ log p x) where
  safe := fun h => w.safe h.1
  pipe := fun h => w.pipe h.1
  request := fun h => w.request h.1
  step := by
    rintro p x y d ⟨inv, ag, ex, eqn, old⟩ before go effects
    have next := ag.of_step G.runRule go
    have path := rowPrefixNext ex (eqn.symm ▸ (step_next go).1)
    exact ⟨w.step inv before go effects, next, by simpa [List.append_assoc] using path.1,
      by simpa [List.append_assoc, atPrefix] using path.2,
      advance inv old before ex eqn path.1 path.2 ag next go effects⟩
  observe := fun h => w.observe h.1
  budget := w.budget
  externalStep := fun h => w.externalStep h.1
  reads := fun h => w.reads h.1
  calls := fun h => w.calls h.1

end ProvableZdr.Llama2c.Composition.CallLegs
