import P256.Proofs.Common.EffectCompose.Advance
import P256.Proofs.Common.Field.Operations.Run.TraceFinish

namespace P256.Proofs.Common.Field
open X86 X86.Machine X86.UserProcess X86Proofs
open _root_.Crypto P256.Proofs.Common.EffectCompose

/-- Append an instruction that observes a declared set of live flags.
Its raw writes agree with the evaluated writes in the composed effect. -/
theorem tracedThenOn [Bindings] {decode b P code E G cs F n goal length}
    (k : TracedBlock decode b P code (fun s => Effect.seq E F s) (n+1) →
      TracedBlock decode b P code goal length)
    (step : StepEffect G cs F) (flags : List StatusFlag)
    (locality : P256.Proofs.Common.EffectCompose.Effect.LocalOn flags F)
    (sub : ∀ x ∈ cs, x ∈ code)
    (full : ∀ s, P s → ∀ w ∈ (E s).writes, w.Full)
    (known : ∀ s, P s → ∀ f ∈ flags, (E s).flag s f ≠ none)
    (mid : ∀ s t, P s → (E s).Holds s t → (∀ bit, Obs ((E s).after s bit) t) →
      (∀ bit, FlagsAgree flags ((E s).after s bit) t) →
      G t ∧ (F t).Avoids code ∧ (F t).rip ≠ b.rip)
    (linked : ∀ s t, P s → (E s).Holds s t → ReadyToStep t → G t → DecodedWithin decode t (F t)) :
    TracedBlock decode b P code E n → TracedBlock decode b P code goal length := by
  intro block
  apply k
  intro s ready loaded hP
  obtain ⟨t, prior, rd, codeT, first, traced⟩ := block s ready loaded hP
  have obs := first.obsAfter (full s hP)
  have agrees := (P256.Proofs.Common.EffectCompose.Effect.Holds.knownFlags_after (h := first)) flags (known s hP)
  obtain ⟨pre, avoid, away⟩ := mid s t hP first obs agrees
  obtain ⟨u, last, ru, second⟩ := step.advances rd (codeT.mono sub) pre away
  have result := (P256.Proofs.Common.EffectCompose.Effect.Holds.seq_on (h₁ := first)) flags locality
    (known s hP) (full s hP) second
  refine ⟨u, prior.trans last, ru, second.codeIn avoid codeT, result, ?_⟩
  apply StoreTrace.append (traced.mono (fun _ h => writesByte_seq.mpr (.inl h))) prior
  obtain ⟨ws, found, bound⟩ := linked s t hP first rd pre
  exact StoreTrace.one found (fun a h => writesByte_seq.mpr (.inr
    ((locality.writes _ _ (obs true) (agrees true)).symm ▸ bound a h)))

macro "trace_advance_then_on " flags:term " using " step:term " using " row:term : tactic => `(tactic| (
  refine P256.Proofs.Common.Field.tracedThenOn ?k $step $flags ?loc ?sub ?full ?known ?mid ?linked
  try (case loc => simp (config := { decide := true }) only [x86_local_on])
  try (case sub => x86_sub)
  try (case full => x86_full)
  try (case known => intro s hP i hi; simp only [List.mem_singleton] at hi; subst i; x86_norm)
  try (case mid => advance_mid_on)
  case linked => intro s t hP hH ready pre; exact $row t (hH.rip_of (by x86_norm <;> rfl)) ready pre
  case' k => x86_norm))

end P256.Proofs.Common.Field
