import P256.Proofs.Common.EffectCompose.Advance

namespace P256.Proofs.Common.Field
open X86 X86.Machine X86.UserProcess X86Proofs
open P256.Proofs.Common.EffectCompose (FlagsAgree)

/-- Fix the start and instruction count of an advance triple. Fixing the start
also lets a suffix extend an existing execution whose length depends on its input. -/
def RunAt [Bindings] (s : RamState) (n : Nat) (b : ReturnBoundary)
    (P : RamState → Prop) (code : CodeMap) (Q : RamState → RamState → Prop) : Prop :=
  ReadyToStep s → CodeIn code s → P s →
    ∃ t, Advances b n s t ∧ ReadyToStep t ∧ CodeIn code t ∧ Q s t

namespace RunAt
variable [Bindings] {b : ReturnBoundary} {P G : RamState → Prop} {code site : CodeMap}
    {E F : RamState → Effect} {Q Q' : RamState → RamState → Prop} {s : RamState} {n count : Nat}

theorem first (k : RunAt s 1 b P code (Effect.post (fun a => F a)) → RunAt s count b P code Q)
    (step : StepEffect G site F) (sub : ∀ x ∈ site, x ∈ code) (pre : ∀ r, P r → G r)
    (avoid : ∀ r, P r → (F r).Avoids code) (next : ∀ r, P r → (F r).rip ≠ b.rip) :
    RunAt s count b P code Q := by
  apply k
  intro rd ld hp
  obtain ⟨u,one,ru,held⟩ := step.advances rd (ld.mono sub) (pre s hp) (next s hp)
  exact ⟨u,one,ru,held.codeIn (avoid s hp) ld,held⟩

theorem next (k : RunAt s (n+1) b P code (Effect.post (fun a => Effect.seq E F a)) → RunAt s count b P code Q)
    (step : StepEffect G site F) (loc : Effect.Local F) (sub : ∀ x ∈ site, x ∈ code)
    (full : ∀ r, P r → ∀ w ∈ (E r).writes, w.Full)
    (mid : ∀ r t, P r → (E r).Holds r t → (∀ v, Obs ((E r).after r v) t) →
      G t ∧ (F t).Avoids code ∧ (F t).rip ≠ b.rip)
    (prior : RunAt s n b P code (Effect.post E)) : RunAt s count b P code Q := by
  apply k
  intro rd ld hp
  obtain ⟨t,run,rt,lt,held⟩ := prior rd ld hp
  obtain ⟨good,away,cont⟩ := mid s t hp held (held.obsAfter (full s hp))
  obtain ⟨u,one,ru,hf⟩ := step.advances rt (lt.mono sub) good cont
  exact ⟨u,run.trans one,ru,hf.codeIn away lt,held.seq loc (full s hp) hf⟩

theorem nextOn (k : RunAt s (n+1) b P code (Effect.post (fun a => Effect.seq E F a)) → RunAt s count b P code Q)
    (step : StepEffect G site F) (flags : List StatusFlag) (loc : EffectCompose.Effect.LocalOn flags F)
    (sub : ∀ x ∈ site, x ∈ code) (full : ∀ r, P r → ∀ w ∈ (E r).writes, w.Full)
    (known : ∀ r, P r → ∀ i ∈ flags, (E r).flag r i ≠ none)
    (mid : ∀ r t, P r → (E r).Holds r t → (∀ v, Obs ((E r).after r v) t) →
      (∀ v, FlagsAgree flags ((E r).after r v) t) → G t ∧ (F t).Avoids code ∧ (F t).rip ≠ b.rip)
    (prior : RunAt s n b P code (Effect.post E)) : RunAt s count b P code Q := by
  apply k
  intro rd ld hp
  obtain ⟨t,run,rt,lt,held⟩ := prior rd ld hp
  obtain ⟨good,away,cont⟩ := mid s t hp held (held.obsAfter (full s hp))
    (EffectCompose.Effect.Holds.knownFlags_after (h := held) flags (known s hp))
  obtain ⟨u,one,ru,hf⟩ := step.advances rt (lt.mono sub) good cont
  exact ⟨u,run.trans one,ru,hf.codeIn away lt,EffectCompose.Effect.Holds.seq_on (h₁ := held) flags loc (known s hp) (full s hp) hf⟩

/-- Keep a fact about an intermediate state while proving the rest of the block. -/
theorem checkpoint {test : RamState → RamState → Prop}
    (k : RunAt s n b P code (Effect.post E) → RunAt s count b P code Q)
    (full : ∀ r, P r → ∀ w ∈ (E r).writes, w.Full)
    (mark : ∀ r t, P r → (E r).Holds r t → (∀ v, Obs ((E r).after r v) t) → test r t)
    (prior : RunAt s n b P code (Effect.post E)) :
    RunAt s count b P code (fun r t => Q r t ∧ ∃ u, Advances b n r u ∧ test r u) := by
  intro rd ld hp
  obtain ⟨mid,steps,_,_,held⟩ := prior rd ld hp
  obtain ⟨t,total,rt,lt,post⟩ := k prior rd ld hp
  exact ⟨t,total,rt,lt,post,mid,steps,mark _ _ hp held (held.obsAfter (full s hp))⟩

theorem finish (post : ∀ r t, P r → (E r).Holds r t → (F r).Holds r t)
    (prior : RunAt s n b P code (Effect.post E)) : RunAt s n b P code (Effect.post F) := by
  intro rd ld hp
  obtain ⟨t,run,rt,lt,held⟩ := prior rd ld hp
  exact ⟨t,run,rt,lt,post s t hp held⟩

end RunAt

macro "timed_begin " step:term : tactic => `(tactic| (
  refine P256.Proofs.Common.Field.RunAt.first ?k $step ?sub ?pre ?av ?next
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

macro "timed_then " step:term : tactic => `(tactic| (
  refine P256.Proofs.Common.Field.RunAt.next
    ?k $step ?loc ?sub ?full ?mid
  try (case loc => x86_local)
  try (case sub => x86_sub)
  try (case full => x86_full)
  try (case mid => advance_mid)
  case' k => x86_norm))

macro "timed_then_on " flags:term " using " step:term : tactic => `(tactic| (
  refine P256.Proofs.Common.Field.RunAt.nextOn
    ?k $step $flags ?loc ?sub ?full ?known ?mid
  try (case loc => simp (config := { decide := true }) only [x86_local_on])
  try (case sub => x86_sub)
  try (case full => x86_full)
  try (case known =>
    intro s hP i hi
    simp only [List.mem_singleton] at hi
    subst i
    x86_norm)
  try (case mid => advance_mid_on)
  case' k => x86_norm))

syntax "timed_finish" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| timed_finish $[[$ls,*]]?) => do
    let ls := ls.map (·.getElems) |>.getD #[]
    `(tactic| (
      apply P256.Proofs.Common.Field.RunAt.finish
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

end P256.Proofs.Common.Field
