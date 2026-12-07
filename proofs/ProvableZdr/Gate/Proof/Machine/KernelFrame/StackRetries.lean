import ProvableZdr.Gate.Proof.Machine.ChildWalk

namespace ProvableZdr.Gate.Proof.KernelFrame
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls

/-- Each stack retry extends a mapping found at the end of the interval, with its
original permissions and backing kind. -/
inductive Grows (k : KernelData) : KernelData → Prop where
  | refl : Grows k k
  | grow {v} : Grows k v → ∀ id start count region,
      v.mappingAt? id ((start + count) * BackingStore.pageSize) = some region →
      Grows k (StackGrowth.grow v id start count region.permissions region.kind)

theorem Grows.quiet {k v} (growth : Grows k v) : Quiet k v := by
  induction growth with
  | refl => exact .refl _
  | grow _ _ _ _ _ _ prior => exact prior.trans (.grow ..)

theorem Grows.induct_state {k u} (growth : Grows k u) {A : KernelData → Prop}
    (old : A k) (keep : ∀ v id start count region,
      v.mappingAt? id ((start + count) * BackingStore.pageSize) = some region →
      A v → A (StackGrowth.grow v id start count region.permissions region.kind)) : A u := by
  induction growth with
  | refl => exact old
  | grow _ _ _ _ _ hit prior => exact keep _ _ _ _ _ hit prior

/-- The growth branch records the error raised by the original body and the mapping
selected at its boundary. This lets callers carry properties of pre-existing pages. -/
theorem stack_retries_with {α : Type} {body : SysM α} {ctx last : Context} {v : α}
    {S : KernelData → Prop} {Q : α → KernelData → Prop} (old : S ctx.kernel)
    (grow : ∀ {c : Context} {id start count rem stack}, S c.kernel →
      body.run c = .error (.input (.grewStack id start count rem)) →
      c.kernel.mappingAt? ⟨id⟩ ((start + count) * BackingStore.pageSize) = some stack →
      S (StackGrowth.grow c.kernel ⟨id⟩ start count stack.permissions stack.kind))
    (keep : ∀ {c : Context} {u value}, S c.kernel → body.run c = .ok (value, u) → Q value u.kernel)
    (ran : (growingStacks body).run ctx = .ok (v,last)) : Q v last.kernel := by
  unfold growingStacks at ran
  dsimp only [StateT.run] at ran
  generalize fuelEq : ctx.answers.length + 1 = fuel at ran
  generalize stateEq : ctx.kernel = state at ran old
  generalize answersEq : ctx.answers = answers at ran
  clear fuelEq answersEq stateEq
  induction fuel generalizing state answers with
  | zero => contradiction
  | succ fuel ih =>
    conv at ran => lhs; whnf
    split at ran
    · rename_i id start count rem failed
      dsimp only at ran
      split at ran
      · exact ih _ (grow old failed (by assumption)) _ ran
      · contradiction
    · rename_i value next result
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj ran)
      exact @keep _ next value old result
    · contradiction

theorem stack_retries {α : Type} {body : SysM α} {ctx last : Context} {v : α}
    {Q : α → KernelData → Prop}
    (keep : ∀ {c : Context} {u value}, Grows ctx.kernel c.kernel →
      body.run c = .ok (value, u) → Q value u.kernel)
    (ran : (growingStacks body).run ctx = .ok (v,last)) : Q v last.kernel :=
  stack_retries_with (S := Grows ctx.kernel) .refl (fun h _ boundary => h.grow _ _ _ _ boundary) keep ran

end ProvableZdr.Gate.Proof.KernelFrame
