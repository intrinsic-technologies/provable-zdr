import P256.Proofs.SignatureFromDer.Parser.ReadSlice.Execution

namespace P256.Proofs.Sec1
open X86 X86.Machine X86.UserProcess X86Proofs

/-- A straight-line raw block with an exact instruction count. -/
def CountedBlock [Bindings] (b : ReturnBoundary) (P : RamState → Prop) (code : CodeMap)
    (effect : RamState → Effect) (n : Nat) : Prop :=
  ∀ s, ReadyToStep s → CodeIn code s → P s →
    ∃ t, Advances b n s t ∧ ReadyToStep t ∧ CodeIn code t ∧ (effect s).Holds s t

namespace CountedBlock
variable [Bindings] {b : ReturnBoundary} {P G : RamState → Prop} {code site : CodeMap}
  {E F goal : RamState → Effect} {n count : Nat}

theorem first (k : CountedBlock b P code (fun s => F s) 1 → CountedBlock b P code goal count)
    (step : StepEffect G site F) (sub : ∀ x ∈ site, x ∈ code) (pre : ∀ s, P s → G s)
    (avoid : ∀ s, P s → (F s).Avoids code) (bound : ∀ s, P s → (F s).rip ≠ b.rip) : CountedBlock b P code goal count := by
  apply k
  intro s rd ld hp
  obtain ⟨t,run,rt,held⟩ := step.advances rd (ld.mono sub) (pre s hp) (bound s hp)
  exact ⟨t,run,rt,held.codeIn (avoid s hp) ld,held⟩

theorem next (k : CountedBlock b P code (fun s => Effect.seq E F s) (n+1) → CountedBlock b P code goal count)
    (step : StepEffect G site F) (loc : Effect.Local F) (sub : ∀ x ∈ site, x ∈ code)
    (full : ∀ s, P s → ∀ w ∈ (E s).writes, w.Full)
    (mid : ∀ s t, P s → (E s).Holds s t → (∀ v, Obs ((E s).after s v) t) → G t ∧ (F t).Avoids code)
    (bound : ∀ t, G t → (F t).rip ≠ b.rip) (before : CountedBlock b P code E n) : CountedBlock b P code goal count := by
  apply k
  intro s rd ld hp
  obtain ⟨t,run,rt,lt,held⟩ := before s rd ld hp
  obtain ⟨good,away⟩ := mid s t hp held (held.obsAfter (full s hp))
  obtain ⟨u,one,ru,hf⟩ := step.advances rt (lt.mono sub) good (bound t good)
  exact ⟨u,run.trans one,ru,hf.codeIn away lt,held.seq loc (full s hp) hf⟩

theorem finish (post : ∀ s t, P s → (E s).Holds s t → (F s).Holds s t)
    (block : CountedBlock b P code E n) : CountedBlock b P code F n := by
  intro s rd ld hp
  obtain ⟨t,run,rt,lt,held⟩ := block s rd ld hp
  exact ⟨t,run,rt,lt,post s t hp held⟩

end CountedBlock

macro "counted_begin " t:term : tactic => `(tactic| (
  refine CountedBlock.first ?k $t ?sub ?pre ?av ?boundary
  try (case sub => x86_sub)
  try (case pre => solve | x86_carry_begin)
  try (case av => solve | x86_carry_av)
  case' k => x86_norm))

macro "counted_then " t:term : tactic => `(tactic| (
  refine CountedBlock.next ?k $t ?loc ?sub ?full ?mid ?boundary
  try (case loc => x86_local)
  try (case sub => x86_sub)
  try (case full => x86_full)
  try (case mid => solve | x86_mid)
  case' k => x86_norm))

end P256.Proofs.Sec1
