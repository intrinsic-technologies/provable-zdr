import ProvableZdr.Llama2c.ReadCheckpoint.Blocks
import ProvableZdr.Llama2c.Calls.Transformer.Blocks
import ProvableZdr.Llama2c.Main.ScopedSteps

namespace ProvableZdr.Llama2c.Composition.ReturnBlock
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c

/-- An instruction of either return block may read memory and update registers. -/
def ReadOnly {n} : Body KernelData n → Prop
  | .terminate _ => True
  | .letOp op _ tail => (∀ args m value k, op.eval Img.code args m = some (value,k) → k = m) ∧ ReadOnly tail

theorem advance {n} {body : Body KernelData n} (pure : ReadOnly body)
    {count scope m c} (go : body.advance (dialect Img.code) count scope m = some c) :
    ReadOnly c.body ∧ c.store = m := by
  induction count generalizing n m with
  | zero => cases go; exact ⟨pure,rfl⟩
  | succ count ih =>
    cases body with
    | terminate => cases go; exact ⟨pure,rfl⟩
    | letOp op operands tail =>
      simp only [Block.advance,dialect_eval] at go
      split at go
      · rename_i v k ev
        obtain rfl := pure.1 _ _ _ _ ev
        exact ih pure.2 go
      · cases go

set_option maxRecDepth 12000 in
theorem bodies : ReadOnly (Img.Fn.read_checkpoint.b22 Img.place_read_checkpoint) ∧
    ReadOnly (Img.Fn.build_transformer.b1 Img.place_build_transformer) := by
  simp only [Img.Fn.read_checkpoint.b22, Img.Fn.build_transformer.b1, ReadOnly, and_true]
  repeat' constructor
  all_goals intro args m v k ev
  all_goals first
    | (change some (_,m) = some (v,k) at ev; cases ev; rfl)
    | (rw [exec_rip_kernel (by intro t; rfl)] at ev; cases ev; rfl)
    | (rw [exec_pop_kernel (by intro t; rfl)] at ev; split at ev <;> cases ev; rfl)
    | (rw [exec_ret_kernel (by intro t; rfl)] at ev; split at ev <;> cases ev; rfl)

/-- Every proper prefix stays in its original block, at the corresponding
    instruction index, with the exact starting kernel store. -/
theorem interior {n t u F} (walk : StepsN Img.image n t u) (fn : Img.image.func t.fn = some F)
    (inside : t.index + n < (F.counts t.label).length) (pure : ReadOnly t.cursor.body) :
    u.fn = t.fn ∧ u.label = t.label ∧ u.index = t.index + n ∧ u.cursor.store = t.cursor.store := by
  induction walk with
  | zero => exact ⟨rfl,rfl,rfl,rfl⟩
  | @succ n t mid last first tail ih =>
    have more : t.index + 1 < (F.counts t.label).length := by omega
    rw [Thread.step_inside fn more] at first
    split at first
    · rename_i cur go
      cases first
      obtain ⟨remaining, store⟩ := advance pure go
      obtain ⟨name, label, index, mem⟩ := ih fn (by change t.index + 1 + n < (F.counts t.label).length; omega) remaining
      exact ⟨name,label,by simpa only [Nat.add_assoc,Nat.add_comm 1 n] using index,mem.trans store⟩
    · cases first

/-- Remove a deterministic initial segment from the eight-instruction walk. -/
theorem tail {n a b} (prefix_ : StepsN Img.image n a b) {k z} (le : n ≤ k)
    (all : StepsN Img.image k a z) : StepsN Img.image (k-n) b z := by
  induction prefix_ generalizing k with
  | zero => simpa using all
  | @succ n a mid b step rest ih =>
    cases all with
    | zero => omega
    | succ next rest' =>
      cases Thread.Outcome.next.inj (step.symm.trans next)
      simpa using ih (by omega) rest'

/-- Determinism identifies the actual thread with the endpoint of a walk of the same length. -/
theorem unique {n a b c} (left : StepsN Img.image n a b) (right : StepsN Img.image n a c) : b = c := by
  induction left with
  | zero => cases right; rfl
  | succ go _ ih =>
    cases right with
    | succ next rest =>
      cases Thread.Outcome.next.inj (go.symm.trans next)
      exact ih rest

end ProvableZdr.Llama2c.Composition.ReturnBlock
