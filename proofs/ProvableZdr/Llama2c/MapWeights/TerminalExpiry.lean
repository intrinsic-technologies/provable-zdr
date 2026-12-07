import LinuxUserProofs.Musl.WrapperCompose

namespace ProvableZdr.Llama2c.MapWeights
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs.VM

/-- Stop at an endpoint that remains valid after any finite sequence of
    independently accepted expiries. -/
theorem stopAfterExpiries {img : Image KernelData} {K : Knows} {L : Lifting img K} {tid α}
    {obs : KernelState → Decision → List α} {Q : List α → Thread KernelData → Prop} {acc}
    {u : Thread KernelData} (initial : Q acc u)
    (stable : ExpiryLocalImage img → ∀ k, TimersExpired u.cursor.store k → Q acc (u.withStore k)) :
    CallsSegment L tid obs Q 0 acc u := by
  let I := fun (_ : Nat) (a : List α) (v : Thread KernelData) =>
    a = acc ∧ (v = u ∨ ∃ k, ExpiryLocalImage img ∧ TimersExpired u.cursor.store k ∧ v = u.withStore k)
  refine ⟨I, ?_, ?_, rfl, Or.inl rfl⟩
  · rintro _ _ _ ⟨rfl, rfl | ⟨k, loc, ex, rfl⟩⟩
    · exact .inl initial
    · exact .inl (stable loc k ex)
  · rintro loc _ _ _ file opened state deadline tm ⟨rfl, rfl | ⟨k, _, ex, rfl⟩⟩ found target armed
    · exact ⟨rfl, .inr ⟨_, loc, (TimersExpired.refl _).appendExpiry tm found target armed, rfl⟩⟩
    · exact ⟨rfl, .inr ⟨_, loc, ex.appendExpiry tm found target armed, rfl⟩⟩

/-- Reflect a returning endpoint of a store-fault-capable contract through
    the native expiry-stable return rule. -/
theorem returnAfterExpiries {img : Image KernelData} {K : Knows} {L : Lifting img K}
    {mayFault : Bool} {S : CallsSpec mayFault} {c : S.Ctx} {s : List (Frame KernelData)}
    {tid α} {obs : KernelState → Decision → List α} {acc rs}
    {u : Thread KernelData} {F : Func KernelData} {o : Output Value KernelData Reg.count}
    (hf : img.func u.fn = some F) (last : ¬ u.index + 1 < (F.counts u.label).length)
    (loc : ExpiryLocalImage img → ExpiryLocal img.code u.cursor.body) (hs : u.stack = s)
    (hout : u.cursor.finish (dialect img.code) = .returned o) (post : S.post c o rs)
    (kept : ∀ out : Output Value KernelData Reg.count, ExpiryKeeps (fun k => S.post c {out with store := k} rs)) :
    CallsSegment L tid obs (CallsEnd (K := K) img S c s tid obs acc) 0 (acc ++ callsObserved obs rs) u := by
  let R : CallsSpec := {Ctx := S.Ctx, pre := S.pre, post := S.post}
  obtain ⟨I,step,expire,ini⟩ := LinuxUserProofs.Musl.segment_returned (L := L) (tid := tid)
    (s := s) (S := R) (c := c) (obs := obs) (acc := acc) hf last loc hs hout post kept
  refine ⟨I, ?_, expire, ini⟩
  intro n a w h
  apply (step n a w h).imp_left
  intro e
  rcases e.returnOrStop with ⟨out, trace, ret, ok, seen⟩ | ⟨_, _, never, _⟩
  · exact CallsEnd.of_returnThread ret ok seen
  · exact False.elim never

private theorem advanceNone {code : CodeMap} {n} {body : Body KernelData n}
    (localBody : ExpiryLocal code body) {count v k}
    (failed : body.advance (dialect code) count v k = none)
    (f : OpenFileId) (s : Timerfd.State) (dl : Deadline) (tm : TimeState) :
    body.advance (dialect code) count v (expiredKernel k f s dl tm) = none := by
  induction count generalizing n k with
  | zero => contradiction
  | succ j ih =>
    cases body with
    | terminate _ => contradiction
    | letOp op operands next =>
      obtain ⟨comm,_,tail⟩ := localBody
      simp only [Block.advance, dialect] at failed ⊢
      rw [comm]
      cases h : op.eval code (v.select operands) k with
      | none => rfl
      | some p =>
        obtain ⟨val,k'⟩ := p
        rw [h] at failed
        exact ih tail failed

theorem stuckInsideExpiry {img : Image KernelData} {F : Func KernelData} (u : Thread KernelData)
    (func : img.func u.fn = some F) (inside : u.index+1 < (F.counts u.label).length)
    (body : ExpiryLocal img.code u.cursor.body) (failed : u.step img = .stuck)
    {k} (expired : TimersExpired u.cursor.store k) : (u.withStore k).step img = .stuck := by
  rw [Thread.step_inside func inside] at failed
  rw [Thread.step_inside (t := u.withStore k) func inside]
  cases old : u.cursor.advance (dialect img.code) (F.counts u.label)[u.index] with
  | some cursor => rw [old] at failed; cases failed
  | none =>
    have stays {a b : KernelData} (h : TimersExpired a b)
        (no : u.cursor.body.advance (dialect img.code) (F.counts u.label)[u.index] u.cursor.scope a = none) :
        u.cursor.body.advance (dialect img.code) (F.counts u.label)[u.index] u.cursor.scope b = none := by
      induction h with
      | refl => exact no
      | expire tm _ _ _ _ ih => exact ih (advanceNone body no _ _ _ tm)
    have no : (u.withStore k).cursor.advance (dialect img.code) (F.counts u.label)[u.index] = none := stays expired old
    simp only [Thread.withStore_label,Thread.withStore_index,no]

end ProvableZdr.Llama2c.MapWeights
