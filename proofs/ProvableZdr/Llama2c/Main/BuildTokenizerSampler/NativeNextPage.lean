import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Interior

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler
open X86 X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM

private theorem nextPageWrites (ws : List Write) (s : KernelState) :
    (applyWrites s ws).external.backing.nextPage = s.external.backing.nextPage := by
  induction ws generalizing s with
  | nil => rfl
  | cons w tail ih =>
    rw [applyWrites_cons,ih]
    rcases w with ⟨dst,v⟩
    cases dst <;> first | rfl | exact nextPage_memStore _ _ _

private theorem nextPageOp {n} (op : OpOn KernelData n) {code args old result new_}
    (ev : op.eval code args old = some (result,new_)) :
    new_.backing.nextPage = old.backing.nextPage := by
  cases op <;> simp only [OpOn.eval] at ev
  all_goals first
    | contradiction
    | (cases ev; rfl)
    | (split at ev <;> cases ev; first | rfl | exact (nextPageWrites _ _).trans (by rw [Op.state_external_kernel]))

private theorem nextPageFinish {n} (body : Body KernelData n) {code scope old new_}
    (result : transferStore (body.eval (dialect code) scope old) = some new_) :
    new_.backing.nextPage = old.backing.nextPage := by
  induction body generalizing old with
  | terminate term => rw [terminator_store _ _ _ _ _ result]
  | letOp op ops body ih =>
    simp only [Block.eval,dialect_eval] at result
    split at result
    · rename_i v k ev
      exact (ih result).trans (nextPageOp op ev)
    · contradiction

private theorem nextPageAdvance {n} {body : Body KernelData n} {code count scope old c}
    (go : body.advance (dialect code) count scope old = some c) :
    c.store.backing.nextPage = old.backing.nextPage := by
  induction count generalizing n old with
  | zero => cases go; rfl
  | succ count ih =>
    cases body with
    | terminate => cases go; rfl
    | letOp op args tail =>
      simp only [Block.advance,dialect_eval] at go
      split at go
      · rename_i v k ev
        exact (ih go).trans (nextPageOp op ev)
      · contradiction

/-- A successful lifted thread step writes existing backing pages and preserves the next page identifier. -/
theorem threadNextPage {img : Image KernelData} {t u} (step : Thread.step img t = .next u) :
    u.cursor.store.backing.nextPage = t.cursor.store.backing.nextPage := by
  obtain ⟨F,found⟩ := Thread.step_func step (by simp)
  by_cases inside : t.index+1 < (F.counts t.label).length
  · rw [Thread.step_inside found inside] at step
    cases moved : t.cursor.advance (dialect img.code) (F.counts t.label)[t.index] with
    | none => simp [moved] at step
    | some c =>
      simp only [moved,Thread.Outcome.next.injEq] at step
      subst u
      exact nextPageAdvance moved
  · rw [Thread.step_last found inside] at step
    exact nextPageFinish _ (transfer_store step)

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler
