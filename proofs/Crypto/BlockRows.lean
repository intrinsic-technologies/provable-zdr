import Crypto.TracedBlock

namespace Crypto
open X86 X86.Machine X86.UserProcess X86Proofs

/-- Physical raw rule used at one instruction in an existing straight-line proof. -/
structure BlockRow where
  pc : BitVec 64
  effect : RamState → Effect
  guard : RamState → Prop := fun _ => True

def BlockRow.ofStep [Bindings] (pc : BitVec 64) {bytes : List UInt8} {guard : RamState → Prop}
    {effect : RamState → Effect} (_ : StepEffect guard (codeRange pc bytes) effect) : BlockRow :=
  ⟨pc, effect, guard⟩

def BlockRow.Registered (decode : RamState → Option (List Write)) (rows : List BlockRow) : Prop :=
  ∀ row ∈ rows, ∀ s, s.RIP = row.pc → DecodedWithin decode s (row.effect s)

/-- Registration may use the actual ready state and its raw instruction
precondition, as supplied by the source block proof. -/
def BlockRow.Checked [Bindings] (decode : RamState → Option (List Write)) (rows : List BlockRow) : Prop :=
  ∀ row ∈ rows, ∀ s, s.RIP = row.pc → ReadyToStep s → row.guard s → DecodedWithin decode s (row.effect s)

theorem BlockRow.Registered.checked [Bindings] {decode rows} (h : BlockRow.Registered decode rows) :
    BlockRow.Checked decode rows := fun row member s pc _ _ => h row member s pc

/-- The original raw block theorem can discard tracing; its proof then needs
no proof about an external instruction table. -/
theorem BlockRow.ignore (rows : List BlockRow) : BlockRow.Registered (fun _ => some []) rows := by
  intro _ _ _ _
  exact ⟨[], rfl, by rintro _ ⟨_, h, _⟩; cases h⟩

variable [Bindings] {decode : RamState → Option (List Write)} {b : ReturnBoundary}
  {P G : RamState → Prop} {code cs : CodeMap} {E F result : RamState → Effect} {n count : Nat}

theorem TracedBlock.startWithGuard (k : TracedBlock decode b P code (fun s => E s) 1 → TracedBlock decode b P code result count)
    (step : StepEffect G cs E) (sub : ∀ a ∈ cs, a ∈ code)
    (guard : ∀ s, P s → G s) (avoid : ∀ s, P s → (E s).Avoids code)
    (next : ∀ s, P s → (E s).rip ≠ b.rip) (linked : ∀ s, P s → ReadyToStep s → G s → DecodedWithin decode s (E s)) : TracedBlock decode b P code result count :=
  k (TracedBlock.firstChecked step sub guard avoid next linked)

theorem TracedBlock.continueWithGuard (k : TracedBlock decode b P code (fun s => Effect.seq E F s) (n+1) → TracedBlock decode b P code result count)
    (step : StepEffect G cs F) (loc : Effect.Local F) (sub : ∀ a ∈ cs, a ∈ code)
    (full : ∀ s, P s → ∀ w ∈ (E s).writes, w.Full)
    (mid : ∀ s t, P s → (E s).Holds s t → (∀ v, Obs ((E s).after s v) t) →
      G t ∧ (F t).Avoids code ∧ (F t).rip ≠ b.rip)
    (linked : ∀ s t, P s → (E s).Holds s t → ReadyToStep t → G t → DecodedWithin decode t (F t)) :
    TracedBlock decode b P code E n → TracedBlock decode b P code result count :=
  fun block => k (block.thenChecked step loc sub full mid linked)

end Crypto
