import Crypto.RawStoreTrace

namespace Crypto
open X86 X86.Machine X86.UserProcess X86Proofs

/-- An ordinary block gives its endpoint effect and bounds every decoded store
at the instruction where it took place by the writes of that endpoint effect. -/
def TracedBlock [Bindings] (decode : RamState → Option (List Write)) (b : ReturnBoundary)
    (pre : RamState → Prop) (code : CodeMap) (E : RamState → Effect) (length : Nat) : Prop :=
  ∀ s, ReadyToStep s → CodeIn code s → pre s →
    ∃ t, Advances b length s t ∧ ReadyToStep t ∧ CodeIn code t ∧ (E s).Holds s t ∧
      StoreTrace decode b s length (WritesByte (E s).writes)

/-- The registered instruction and the raw instruction model cover the same
memory destinations or the raw model conservatively includes them. -/
def DecodedWithin (decode : RamState → Option (List Write)) (s : RamState) (e : Effect) : Prop :=
  ∃ ws, decode s = some ws ∧ ∀ a, WritesByte ws a → WritesByte e.writes a

theorem DecodedWithin.of_components {decode s e} {ws : List Write}
    (row : decode s = some ws) (components : ws.map Write.component = e.writes.map Write.component) :
    DecodedWithin decode s e := by
  refine ⟨ws, row, ?_⟩
  rintro a ⟨w, present, covers⟩
  have mem : w.component ∈ ws.map Write.component := List.mem_map.mpr ⟨w, present, rfl⟩
  rw [components] at mem
  obtain ⟨w', written, same⟩ := List.mem_map.mp mem
  exact ⟨w', written, same ▸ covers⟩

namespace TracedBlock
variable [Bindings] {decode : RamState → Option (List Write)} {b : ReturnBoundary}
  {P G : RamState → Prop} {code cs : CodeMap} {E E' F : RamState → Effect} {n : Nat}

theorem firstChecked (step : StepEffect G cs E) (sub : ∀ x ∈ cs, x ∈ code)
    (guard : ∀ s, P s → G s) (avoid : ∀ s, P s → (E s).Avoids code)
    (inside : ∀ s, P s → (E s).rip ≠ b.rip)
    (linked : ∀ s, P s → ReadyToStep s → G s → DecodedWithin decode s (E s)) : TracedBlock decode b P code E 1 := by
  intro s ready loaded pre
  obtain ⟨t, run, ready', held⟩ := step.advances ready (loaded.mono sub) (guard s pre) (inside s pre)
  obtain ⟨ws, row, bound⟩ := linked s pre ready (guard s pre)
  exact ⟨t, run, ready', held.codeIn (avoid s pre) loaded, held,
    StoreTrace.one row bound⟩

theorem thenChecked (block : TracedBlock decode b P code E n) (step : StepEffect G cs F)
    (locality : Effect.Local F) (sub : ∀ x ∈ cs, x ∈ code)
    (full : ∀ s, P s → ∀ w ∈ (E s).writes, w.Full)
    (mid : ∀ s t, P s → (E s).Holds s t → (∀ v, Obs ((E s).after s v) t) →
      G t ∧ (F t).Avoids code ∧ (F t).rip ≠ b.rip)
    (linked : ∀ s t, P s → (E s).Holds s t → ReadyToStep t → G t → DecodedWithin decode t (F t)) :
    TracedBlock decode b P code (Effect.seq E F) (n+1) := by
  intro s ready loaded pre
  obtain ⟨t, run, ready', loaded', held, oldTrace⟩ := block s ready loaded pre
  have obs := held.obsAfter (full s pre)
  obtain ⟨guard, avoid, inside⟩ := mid s t pre held obs
  obtain ⟨u, single, ready'', final⟩ := step.advances ready' (loaded'.mono sub) guard inside
  refine ⟨u, run.trans single, ready'', final.codeIn avoid loaded', held.seq locality (full s pre) final, ?_⟩
  apply StoreTrace.append (oldTrace.mono (fun _ h => writesByte_seq.mpr (.inl h))) run
  obtain ⟨ws, row, bound⟩ := linked s t pre held ready' guard
  apply StoreTrace.one row
  intro a h
  exact writesByte_seq.mpr (.inr ((locality.writes _ _ (obs true)).symm ▸ bound a h))

end TracedBlock
end Crypto
