import ProvableZdr.Mallocng.ScratchDepth.Interior.ShiftedCursor
import LinuxUserProofs.VM.CallContract

namespace ProvableZdr.Mallocng.ScratchDepth.Interior
open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM

private theorem return_files {n cm} {body : Body KernelData n} (loc : ExpiryLocal cm body)
    {v : Values Value n} {k o} (ret : body.eval (dialect cm) v k = .returned o) : o.store.openFiles = k.openFiles := by
  induction body generalizing k with
  | terminate term =>
    cases term <;> simp only [Block.eval,Terminator.eval] at ret
    all_goals first | contradiction | (cases ret <;> rfl) | split at ret <;> contradiction
  | letOp op args tail ih =>
    obtain ⟨_,fields,localTail⟩ := loc
    simp only [Block.eval,dialect] at ret
    cases got : op.eval cm (v.select args) k with
    | none => rw [got] at ret; contradiction
    | some pair =>
      obtain ⟨val,next⟩ := pair
      rw [got] at ret
      have same := congrArg KernelData.openFiles (fields _ _ _ _ got)
      exact (ih localTail ret).trans same

private theorem return_history {a b} (hist : TimersExpired a b)
    {n cm} {body : Body KernelData n} (loc : ExpiryLocal cm body) {v : Values Value n} :
    ∀ o, body.eval (dialect cm) v a = .returned o → ∃ k', TimersExpired o.store k' ∧
      body.eval (dialect cm) v b = .returned {o with store := k'} := by
  induction hist with
  | refl => exact fun o ret => ⟨_,.refl _,ret⟩
  | expire tm found target armed rest ih =>
    intro o ret
    have files := return_files loc ret
    obtain ⟨k',he,out⟩ := ih _ (returned_expired loc ret _ _ _ tm)
    exact ⟨k',.expire tm (by rw [files]; exact found) target armed he,out⟩

/-- The final native return keeps the tag and values of the original output.
    Its actual store has the corresponding history of armed-timer expiries. -/
theorem Shifted.returnedStore {img : Image KernelData} {source actual stack o}
    (shift : Shifted source actual) (locality : ExpiryLocal img.code source.cursor.body)
    (ret : ReturnThread img stack o source) :
    ∃ k', TimersExpired o.store k' ∧ ReturnThread img stack {o with store := k'} actual := by
  obtain ⟨k,times,rfl⟩ := shift
  obtain ⟨F,fn,last,frames,done_⟩ := ret
  obtain ⟨k',hist,done'⟩ := return_history times locality o done_
  exact ⟨k',hist,F,fn,last,frames,done'⟩

theorem Shifted.returnedPost {img : Image KernelData} {S : CallsSpec false} {c : S.Ctx}
    {source actual stack o rs} (shift : Shifted source actual) (locality : ExpiryLocal img.code source.cursor.body)
    (ret : ReturnThread img stack o source) (post : S.post c o rs)
    (stable : ExpiryKeeps (fun k => S.post c {o with store := k} rs)) :
    ∃ k', TimersExpired o.store k' ∧ ReturnThread img stack {o with store := k'} actual ∧
      S.post c {o with store := k'} rs := by
  obtain ⟨k',history,ret'⟩ := shift.returnedStore locality ret
  exact ⟨k',history,ret',stable.along history post⟩

end ProvableZdr.Mallocng.ScratchDepth.Interior
