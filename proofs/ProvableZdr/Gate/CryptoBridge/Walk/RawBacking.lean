import ProvableZdr.Gate.CryptoBridge.Walk.RawReach

namespace ProvableZdr.Gate.Proof.Crypto
open X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open CryptoBridge
attribute [local instance] bodyBindings

private theorem applyWrites_present {s : RamState} (ws : List Write) {a : BitVec 64}
    (h : s.external[a]?.isSome) : (applyWrites s ws).external[a]?.isSome := by
  induction ws generalizing s with
  | nil => exact h
  | cons w _ ih =>
    rw [applyWrites_cons]
    apply ih
    rcases w with @⟨n, dst, v⟩
    cases dst <;> first | exact h | exact memStore_isSome _ _ _ _ h

/-- Physical writes may replace a byte's value, while every initially present
raw byte stays present on both runs through all owned and peer decisions. -/
theorem KeyReach.backed {text} {table : BodyTable text} {inside b watch r₀ p₀ k₀ j r p k}
    (reach : KeyReach table inside b watch r₀ p₀ k₀ j r p k) (addr : BitVec 64) :
    (r₀.external[addr]?.isSome → r.external[addr]?.isSome) ∧
    (p₀.external[addr]?.isSome → p.external[addr]?.isSome) := by
  induction reach with
  | entry => exact ⟨id, id⟩
  | peer _ _ _ ih => exact ih
  | owned _ _ _ _ _ _ _ full small _ ih =>
    rw [full, small]
    exact ⟨fun h => applyWrites_present _ (ih.1 h), fun h => applyWrites_present _ (ih.2 h)⟩

/-- A byte backed at an interior raw checkpoint stays backed at every later
owned tick, even if peers run between the checkpoint and the observation. -/
theorem KeyReach.backedSince {text} {table : BodyTable text} {inside b watch initial small origin j r p k}
    (here : KeyReach table inside b watch initial small origin j r p k) {before s}
    (entry : Advances b before initial s) (past : before ≤ j) (a : BitVec 64) :
    s.external[a]?.isSome → r.external[a]?.isSome := by
  induction here with
  | entry =>
    obtain rfl : before = 0 := by omega
    cases (advances_zero _ _ _).mp entry
    exact id
  | peer _ _ _ ih => exact ih past
  | @owned j r p k t q u i prev fullStep smallStep linux fullCPU smallCPU frame full sub away ih =>
    by_cases last : before = j+1
    · subst before
      have same := RunResult.outOfFuel.inj (Option.some.inj
        (entry.symm.trans (prev.owned fullStep smallStep linux fullCPU smallCPU frame full sub away).rawAdvances.1))
      cases same
      exact id
    · rw [full]
      exact fun h => applyWrites_present _ (ih (by omega) h)

end ProvableZdr.Gate.Proof.Crypto
