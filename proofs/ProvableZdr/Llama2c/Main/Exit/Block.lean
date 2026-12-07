import ProvableZdr.Llama2c.Main.Exit.Travel

namespace ProvableZdr.Llama2c.Main.Exit

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img Spec Composition

/-- A block's operations only read registers and memory, or store into a guarded range. -/
def Guarded {n} : Body KernelData n → Prop
  | .terminate _ => True
  | .letOp op _ tail => (∀ args m value k, op.eval code args m = some (value,k) → NativeStore m k) ∧ Guarded tail

theorem Guarded.advance {n} {body : Body KernelData n} (h : Guarded body)
    {count args m c} (go : body.advance (dialect code) count args m = some c) :
    Guarded c.body ∧ NativeStore m c.store := by
  induction count generalizing n m with
  | zero => cases go; exact ⟨h,.same⟩
  | succ n ih =>
    cases body with
    | terminate => cases go; exact ⟨h,.same⟩
    | letOp op operands tail =>
      simp only [Block.advance,dialect_eval] at go
      split at go
      · rename_i v k ev
        obtain ⟨held,fr⟩ := ih h.2 go
        exact ⟨held,.trans (h.1 _ _ _ _ ev) fr⟩
      · cases go

theorem Guarded.finish {n} {body : Body KernelData n} (h : Guarded body)
    {args m k} (go : transferStore (body.eval (dialect code) args m) = some k) : NativeStore m k := by
  induction body generalizing m with
  | terminate term => exact (terminator_store code term args m k go) ▸ .same
  | letOp op operands tail ih =>
    simp only [Block.eval,dialect_eval] at go
    split at go
    · rename_i value mid ev
      exact .trans (h.1 _ _ _ _ ev) (ih h.2 go)
    · cases go

/-- Attach an ordinary native basic block to its actual continuation. The
decoded-PC check and store/expiry proofs apply only to instructions executed by this span. -/
theorem prependBlockFrom {endAt F n k t u} (steps : StepsN image n t u) (found : image.func t.fn = some F)
    (within : t.index+n ≤ (F.counts t.label).length) (locality : ExpiryLocal code t.cursor.body)
    (stores : Guarded t.cursor.body)
    (clean : ∀ w : Thread KernelData, w.fn=t.fn → w.label=t.label → t.index ≤ w.index → w.index < t.index+n → (w.index = t.index → w = t) → OrdinaryPC w)
    (tail : ShutdownWalk endAt k u) : ShutdownWalk endAt (k+n) t := by
  induction steps with
  | zero => exact tail
  | @succ n t mid u next rest ih =>
    have pc := clean t rfl rfl (Nat.le_refl _) (by omega) (fun _ => rfl)
    by_cases inside : t.index+1 < (F.counts t.label).length
    · have first := next
      rw [Thread.step_inside found inside] at first
      split at first
      · rename_i cur go
        cases first
        obtain ⟨guard,store⟩ := stores.advance go
        apply ShutdownWalk.move pc locality next store
        apply ih found (by change t.index+1+n ≤ (F.counts t.label).length; omega)
          (locality.advance go 0 {} ⟨.monotonic,0⟩ default).2.1 guard _ tail
        intro w fn block lo hi _
        exact clean w fn block (by change t.index+1 ≤ w.index at lo; omega)
          (by change w.index < t.index+1+n at hi; omega)
          (by intro eq; change t.index+1 ≤ w.index at lo; omega)
      · cases first
    · have done_ : n=0 := by omega
      subst n
      cases rest
      have first := next
      rw [Thread.step_last found inside] at first
      exact .move pc locality next (stores.finish (transfer_store first)) tail

theorem prependBlock {endAt F n k t u} (steps : StepsN image n t u) (found : image.func t.fn = some F)
    (within : t.index+n ≤ (F.counts t.label).length) (locality : ExpiryLocal code t.cursor.body)
    (stores : Guarded t.cursor.body)
    (clean : ∀ w : Thread KernelData, w.fn=t.fn → w.label=t.label → t.index ≤ w.index → w.index < t.index+n → OrdinaryPC w)
    (tail : ShutdownWalk endAt k u) : ShutdownWalk endAt (k+n) t :=
  prependBlockFrom steps found within locality stores (fun w f b lo hi _ => clean w f b lo hi) tail

end ProvableZdr.Llama2c.Main.Exit
