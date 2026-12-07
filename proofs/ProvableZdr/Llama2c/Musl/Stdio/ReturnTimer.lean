import LinuxUserProofs.VM.CallCompose

namespace ProvableZdr.Llama2c.Musl.Stdio.CallReturn
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs.VM

private theorem bodyReturned {img : Image KernelData} {n : Nat} {b : Body KernelData n}
    (locality : ExpiryLocal img.code b) {scope : Values Value n} {k : KernelData} {o}
    (done_ : b.eval (dialect img.code) scope k = .returned o)
    (file state deadline time) :
    b.eval (dialect img.code) scope (expiredKernel k file state deadline time) =
      .returned {o with store := expiredKernel o.store file state deadline time} ∧
    o.store.openFiles = k.openFiles := by
  induction b generalizing k with
  | letOp op operands next ih =>
    obtain ⟨commute, keep, tail⟩ := locality
    simp only [Block.eval, dialect] at done_ ⊢
    cases step : op.eval img.code (scope.select operands) k with
    | none => simp [step] at done_
    | some result =>
      obtain ⟨v, nextStore⟩ := result
      simp only [step] at done_
      rw [commute, step]
      obtain ⟨shift, files⟩ := ih tail done_
      refine ⟨shift, files.trans ?_⟩
      have kept := congrArg KernelData.openFiles (keep _ _ _ _ step)
      exact kept
  | terminate term =>
    change term.eval _ _ _ = .returned _ at done_
    cases term <;> simp only [Terminator.eval] at done_
    all_goals first
      | contradiction
      | cases done_; exact ⟨rfl,rfl⟩
      | split at done_ <;> contradiction

/-- A real expiry before RET leaves the return registers intact. The
    output store records the same expiry after the return block's writes. -/
theorem returnedAfterExpiries {img : Image KernelData} {t : Thread KernelData} {stack o}
    (ret : ReturnThread img stack o t) (locality : ExpiryLocal img.code t.cursor.body)
    {k} (hist : TimersExpired t.cursor.store k) :
    ∃ m, TimersExpired o.store m ∧ ReturnThread img stack {o with store := m} (t.withStore k) := by
  generalize eqn : t.cursor.store = initial at hist
  induction hist generalizing t o with
  | refl =>
    rw [← eqn, Thread.withStore_eq_self rfl]
    exact ⟨o.store, .refl _, ret⟩
  | @expire initial final id opened ts dl tm found target armed rest ih =>
    subst initial
    obtain ⟨F, fn, last, frames, done_⟩ := ret
    obtain ⟨shift, files⟩ := bodyReturned locality done_ id ts dl tm
    let next := t.withStore (expiredKernel t.cursor.store id ts dl tm)
    have r : ReturnThread img stack {o with store := expiredKernel o.store id ts dl tm} next :=
      ⟨F, fn, last, frames, shift⟩
    obtain ⟨m, after_, returned⟩ := ih r locality rfl
    exact ⟨m, .expire tm (files ▸ found) target armed after_, returned⟩

private theorem expiryTrans {a b c} (before : TimersExpired a b) (after_ : TimersExpired b c) :
    TimersExpired a c := by
  induction before with
  | refl => exact after_
  | expire tm hf ht hs _ ih => exact .expire tm hf ht hs (ih after_)

/-- A native return endpoint that stays valid if an expiry happens immediately
    before RET. Its post consumes the actual output and the entire expiry history. -/
theorem atReturned {img : Image KernelData} {K : Knows} {L : Lifting img K} {α : Type}
    {tid : Tid} {obs : KernelState → Decision → List α} {Q : List α → Thread KernelData → Prop}
    {acc t stack o n} (ret : ReturnThread img stack o t)
    (locality : ExpiryLocalImage img → ExpiryLocal img.code t.cursor.body)
    (post : ∀ u m, TimersExpired o.store m → ReturnThread img stack {o with store := m} u → Q acc u) :
    CallsSegment L tid obs Q n acc t := by
  refine ⟨fun _ log u => log = acc ∧ (ExpiryLocalImage img → ExpiryLocal img.code u.cursor.body) ∧
    ∃ m, TimersExpired o.store m ∧ ReturnThread img stack {o with store := m} u, ?_, ?_,
    rfl, locality, o.store, .refl _, ret⟩
  · rintro _ _ u ⟨rfl, _, m, history, actual⟩
    exact .inl (post u m history actual)
  · rintro loc _ _ u file opened state deadline time ⟨rfl, hl, m, history, actual⟩ found target armed
    obtain ⟨next, more, ret'⟩ := returnedAfterExpiries actual (hl loc)
      (.expire time found target armed (.refl _))
    exact ⟨rfl, hl, next, expiryTrans history more, ret'⟩

end ProvableZdr.Llama2c.Musl.Stdio.CallReturn
