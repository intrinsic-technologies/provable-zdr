import ProvableZdr.Llama2c.MapWeights.Layout

namespace ProvableZdr.Llama2c.MapWeights
open X86Proofs X86Proofs.CFG X86Proofs.VM LinuxUser LinuxUserProofs.VM

/-- A strict instruction prefix of one block cannot have taken the final
    transfer. This also applies to blocks ending in a call to another function. -/
theorem blockPrefixFn {t v : Thread KernelData} {F : Func KernelData} {j}
    (lookup : Img.image.func t.fn = some F) (path : StepsN Img.image j t v)
    (strict : j < max 1 ((F.counts t.label).length - t.index)) : v.fn = t.fn := by
  induction path with
  | zero => rfl
  | @succ k t w v first rest ih =>
    have inside : t.index + 1 < (F.counts t.label).length := by omega
    rw [Thread.step_inside lookup inside] at first
    split at first <;> cases first
    apply ih lookup
    change k < max 1 ((F.counts t.label).length - (t.index+1))
    omega

/-- A bounded mapper path whose strict instruction prefixes stay in the mapper.
    The final transfer may enter a different function. -/
def MapperSteps (bound : Nat) (t u : Thread KernelData) : Prop :=
  ∃ n, n ≤ bound ∧ StepsN Img.image n t u ∧
    ∀ {j v}, StepsN Img.image j t v → j < n → v.fn = "memory_map_weights"

namespace MapperSteps
variable {a b c : Thread KernelData} {n m}

theorem steps (h : MapperSteps n a b) : StepsLe Img.image n a b :=
  let ⟨k, le, path, _⟩ := h
  ⟨k, le, path⟩

theorem mono (h : MapperSteps n a b) (le : n ≤ m) : MapperSteps m a b :=
  let ⟨k, hk, path, names⟩ := h
  ⟨k, Nat.le_trans hk le, path, names⟩

private theorem appendNames {n m} (left : StepsN Img.image n a b)
    (first : ∀ {j v}, StepsN Img.image j a v → j < n → v.fn = "memory_map_weights")
    (second : ∀ {j v}, StepsN Img.image j b v → j < m → v.fn = "memory_map_weights") :
    ∀ {j v}, StepsN Img.image j a v → j < n + m → v.fn = "memory_map_weights" := by
  induction left with
  | zero => exact fun path lt => second path (by omega)
  | @succ k t u z step rest ih =>
    intro j v part lt
    cases part with
    | zero => exact first (.zero _) (Nat.zero_lt_succ _)
    | succ edge tail =>
      cases step.symm.trans edge
      exact ih (fun p hp => first (.succ step p) (by omega)) second tail (by omega)

theorem trans (left : MapperSteps n a b) (right : MapperSteps m b c) : MapperSteps (n+m) a c := by
  obtain ⟨i, hi, first, front⟩ := left
  obtain ⟨j, hj, last, back⟩ := right
  exact ⟨i+j,by omega,first.trans last,appendNames first front back⟩

theorem ofBlockPrefix {F : Func KernelData} {n k} {a u : Thread KernelData}
    (lookup : Img.image.func a.fn = some F) (fn : a.fn = "memory_map_weights")
    (path : StepsN Img.image k a u) (le : k ≤ n)
    (within : k ≤ max 1 ((F.counts a.label).length - a.index)) : MapperSteps n a u :=
  ⟨k,le,path,fun pre lt => (blockPrefixFn lookup pre (Nat.lt_of_lt_of_le lt within)).trans fn⟩

theorem blockAt {F : Func KernelData} {b} {v : Regs} {body : Body KernelData} {k : KernelData}
    {frames : Frames} {u : Thread KernelData} {n} (lookup : Img.image.func "memory_map_weights" = some F)
    (edge : (block b body v k frames).blockStep Img.image = .next u)
    (le : max 1 (F.counts b).length ≤ n) : MapperSteps n (block b body v k frames) u :=
  ofBlockPrefix lookup rfl (StepsN.of_blockStep lookup edge) le (Nat.le_refl _)

end MapperSteps
end ProvableZdr.Llama2c.MapWeights
