import LinuxUser.Syscalls.Fork

namespace ProvableZdr.Gate.Proof
open LinuxUser Syscalls

private def ForkValue (v : BitVec 64) :=
  v.toInt < 0 ∨ (1 < v.toInt ∧ v.toInt < pidMaxLimit)

private def ReturnsBounded (m : SysM (BitVec 64)) : Prop :=
  ∀ c v s, m.run c = .ok (v, s) → ForkValue v

private theorem bounded_pure {v : BitVec 64} (ok : ForkValue v) : ReturnsBounded (pure v) := by
  intro c w s ran
  change Except.ok (ε := Stop) (v, c) = .ok (w, s) at ran
  cases ran
  exact ok

private theorem bounded_throw (e : Stop) : ReturnsBounded (throw e) := by
  intro c w s ran
  contradiction

private theorem bounded_bind {α : Type} (m : SysM α) (k : α → SysM (BitVec 64))
    (tail : ∀ v, ReturnsBounded (k v)) : ReturnsBounded (m >>= k) := by
  intro c w s ran
  change ((m.run c).bind fun p => (k p.1).run p.2) = _ at ran
  cases steps : m.run c with
  | error e => simp [steps, Except.bind] at ran
  | ok p =>
    exact tail p.1 p.2 w s (by simpa [steps, Except.bind] using ran)

private theorem bounded_error (err : Errno) : ForkValue err.result := by
  left
  change (BitVec.ofInt 64 (-(err.val : Int))).toInt < 0
  obtain ⟨lo, hi⟩ := err.property
  rw [BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)]
  omega

private theorem bounded_id {id : Nat} (lo : 1 < id) (hi : id < pidMaxLimit) :
    ForkValue (BitVec.ofNat 64 id) := by
  right
  unfold pidMaxLimit at *
  rw [← BitVec.ofInt_natCast, BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)]
  exact ⟨by omega, by omega⟩

private theorem bounded_ite {condition : Prop} [Decidable condition] {yes no : SysM (BitVec 64)}
    (hy : condition → ReturnsBounded yes) (hn : ¬condition → ReturnsBounded no) :
    ReturnsBounded (if condition then yes else no) := by
  split
  · exact hy ‹_›
  · exact hn ‹_›

private theorem bounded_throw_bind {α : Type} (e : Stop) (k : α → SysM (BitVec 64)) :
    ReturnsBounded (throw e >>= k) := by
  intro c v s ran
  contradiction

/-- Every completed return from the parent-side fork handler is negative or
strictly greater than PID 1 and below the kernel PID limit. -/
theorem fork_result_bounds (c s : Context) (v : BitVec 64) (ran : Fork.execute.run c = .ok (v,s)) :
    v.toInt < 0 ∨ (1 < v.toInt ∧ v.toInt < pidMaxLimit) := by
  suffices bounded : ReturnsBounded Fork.execute from bounded c v s ran
  clear ran c v s
  let args : Clone.Arguments := ⟨BitVec.ofNat 32 Signal.SIGCHLD, 0, 0, 0, 0⟩
  change ReturnsBounded (Clone.execute args)
  have fork : args.isFork = true := by unfold args; decide +kernel
  have thread : args.has Clone.CLONE_THREAD = false := by unfold args; decide +kernel
  have parent : args.has Clone.CLONE_PARENT = false := by unfold args; decide +kernel
  have sighand : args.has Clone.CLONE_SIGHAND = false := by unfold args; decide +kernel
  have tidStore : args.has Clone.CLONE_PARENT_SETTID = false := by unfold args; decide +kernel
  have tls : args.has Clone.CLONE_SETTLS = false := by unfold args; decide +kernel
  have stack : (args.stack != 0) = false := by unfold args; decide +kernel
  have flags : (args.flags &&& ~~~Clone.modeledFlags != 0) = false := by unfold args; decide +kernel
  simp (config := {zeta := false}) only [Clone.execute, fork, thread, parent, sighand,
    tidStore, tls, stack, flags, Bool.false_and, Bool.true_and, Bool.or_false,
    Bool.not_false, Bool.false_eq_true, ↓reduceIte]
  repeat' (apply bounded_bind; intro)
  apply bounded_ite
  · intro
    exact bounded_throw_bind _ _
  · intro
    repeat' (apply bounded_bind; intro)
    rename_i choice
    cases choice with
    | failed err _ => exact bounded_pure (bounded_error err)
    | created tid valid _ _ =>
      repeat' first
        | exact bounded_pure (bounded_id valid.1 valid.2)
        | exact bounded_pure (bounded_error _)
        | exact bounded_throw _
        | exact bounded_throw_bind _ _
        | (apply bounded_bind; intro)
        | (split)

end ProvableZdr.Gate.Proof
