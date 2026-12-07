import P256.Proofs.Sec1.CountedBlock

namespace P256.Proofs.Sec1.CountedBlock
open X86 X86.Machine X86.UserProcess X86Proofs

/-- Count a memory instruction whose concrete guard, code preservation and
next PC are obtained from the effect of the prefix. -/
theorem thenWithGuard [Bindings] {b : ReturnBoundary} {P G : RamState → Prop}
    {code site : CodeMap} {E F goal : RamState → Effect} {n count : Nat}
    (k : CountedBlock b P code (fun s => Effect.seq E F s) (n+1) → CountedBlock b P code goal count)
    (step : StepEffect G site F) (locality : Effect.Local F) (sub : ∀ x ∈ site, x ∈ code)
    (full : ∀ s, P s → ∀ w ∈ (E s).writes, w.Full)
    (mid : ∀ s t, P s → (E s).Holds s t → (∀ bit, Obs ((E s).after s bit) t) →
      G t ∧ (F t).Avoids code ∧ (F t).rip ≠ b.rip)
    (before : CountedBlock b P code E n) : CountedBlock b P code goal count := by
  apply k
  intro s ready loaded hp
  obtain ⟨t,ran,rd,ld,held⟩ := before s ready loaded hp
  obtain ⟨guard,avoids,away⟩ := mid s t hp held (held.obsAfter (full s hp))
  obtain ⟨u,one,ru,effect⟩ := step.advances rd (ld.mono sub) guard away
  exact ⟨u,ran.trans one,ru,effect.codeIn avoids ld,held.seq locality (full s hp) effect⟩

macro "counted_effect_begin " step:term : tactic => `(tactic| (
  refine P256.Proofs.Sec1.CountedBlock.first ?k $step ?sub ?pre ?av ?next
  try (case sub => x86_sub)
  try (case pre => intro s hP; (first
    | exact hP.rip | exact ⟨hP.rip⟩ | exact hP | exact hP.1
    | (refine X86Proofs.LoadPre.of_holds (X86Proofs.Effect.start_holds s)
         (X86Proofs.Effect.start_obs s) hP.rip (by x86_addr_obs) ?_
       x86_norm; x86_frame)
    | (refine X86Proofs.StorePre.of_holds (X86Proofs.Effect.start_holds s)
         (X86Proofs.Effect.start_obs s) hP.rip (by x86_addr_obs) ?_ ?_ <;> x86_norm <;> x86_frame)))
  try (case av => intro _ _; x86_avoid)
  try (case next => intro _ _; x86_norm; assumption)
  case' k => x86_norm))

macro "counted_effect_then " step:term : tactic => `(tactic| (
  refine P256.Proofs.Sec1.CountedBlock.thenWithGuard
    ?k $step ?loc ?sub ?full ?mid
  try (case loc => x86_local)
  try (case sub => x86_sub)
  try (case full => x86_full)
  try (case mid => advance_mid)
  case' k => x86_norm))

syntax "counted_effect_finish" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| counted_effect_finish $[[$ls,*]]?) => do
    let ls := ls.map (·.getElems) |>.getD #[]
    `(tactic| (
      apply P256.Proofs.Sec1.CountedBlock.finish
      intro s s' _ hH
      apply hH.weaken
      · x86_norm [$ls,*]
        all_goals (try (repeat constructor <;> rfl))
      · x86_norm [$ls,*]
        all_goals (try (repeat constructor <;> rfl))
      · intro i; cases i <;> x86_norm [$ls,*]
        all_goals (try (repeat constructor <;> rfl))
      · x86_norm [$ls,*]
        all_goals (try (repeat constructor <;> rfl))))

end P256.Proofs.Sec1.CountedBlock
