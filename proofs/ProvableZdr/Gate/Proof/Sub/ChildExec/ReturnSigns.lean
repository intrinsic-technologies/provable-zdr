import ProvableZdr.Gate.Proof.Sub.ChildExec.LimitTransport

namespace ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser LinuxUserProofs Syscalls Extra Extra.ChildTrack

/-- The TEST/JS pairs accept zero and reject any errno that these setters can return. -/
def SetterResult (v : BitVec 64) : Prop := v = 0 ∨ v.msb = true

private def Returns (f : SysM (BitVec 64)) : Prop :=
  ∀ {ctx v last}, f.run ctx = .ok (v,last) → SetterResult v

private theorem Returns.zero : Returns (pure 0) := by
  intro ctx v last ran
  cases ran
  exact .inl rfl

private theorem Returns.error (err : Errno) : Returns (pure err.result) := by
  intro ctx v last ran
  cases ran
  exact .inr (ForkHistory.errno_result_msb err)

private theorem Returns.effect (k : KernelData) : Returns (applyEffect (.returning 0 k)) := by
  intro ctx v last ran
  cases ran
  exact .inl rfl

private theorem Returns.stop (e : Stop) : Returns (throw e) :=
  fun ran => by cases ran

private theorem Returns.next {α : Type} {first : SysM α} {rest : α → SysM (BitVec 64)}
    (after_ : ∀ a, Returns (rest a)) : Returns (first >>= rest) := by
  intro ctx v last ran
  obtain ⟨a,_,_,next⟩ := run_bind_ok ran
  exact after_ a next

private theorem Returns.branch {test : Prop} [Decidable test] {yes no : SysM (BitVec 64)}
    (a : Returns yes) (b : Returns no) : Returns (if test then yes else no) := by split <;> assumption

local macro "setter_step" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible apply Returns.branch
  | with_reducible exact Returns.zero
  | with_reducible exact Returns.error _
  | with_reducible exact Returns.effect _
  | with_reducible exact Returns.stop _
  | with_reducible refine Returns.next (fun _ => ?_)
  | split)

set_option maxHeartbeats 1200000 in
private theorem cred_result (kind : Setresid.Kind) (raw : RawArguments) : Returns (Setresid.execute kind raw) := by
  unfold Setresid.execute
  apply Returns.branch Returns.zero
  refine Returns.next (fun task => ?_)
  refine Returns.next (fun state => ?_)
  cases kind <;> dsimp only <;> repeat' setter_step

set_option maxHeartbeats 1200000 in
private theorem limit_result (args : Prlimit64.Arguments) (zero : args.oldLimit = 0) : Returns (Prlimit64.execute args) := by
  unfold Prlimit64.execute
  simp only [zero,beq_self_eq_true,ite_true]
  apply Returns.branch <;> repeat' setter_step

theorem credential_sign {k raw answers cpu r} (kind : Setresid.Kind)
    (ran : Syscalls.execute k (setresNumber kind) raw answers cpu = .ok r) :
    ∃ v, r.outcome = .returns v ∧ SetterResult v := by
  have lookup : catalog.lookup (setresNumber kind) = some (.returning (Setresid.execute kind)) := by cases kind <;> rfl
  obtain ⟨v,last,_,_,body,out,_⟩ := Files.dispatch_return lookup ran
  exact ⟨v,out,cred_result kind raw body⟩

theorem limit_sign {k raw answers cpu r}
    (zero : (Prlimit64.Arguments.decode raw).oldLimit = 0)
    (input : (Prlimit64.Arguments.decode raw).newLimit ≠ 0 →
      VM.AccessOk k .read (Prlimit64.Arguments.decode raw).newLimit.toNat 16)
    (ran : Syscalls.execute k 302 raw answers cpu = .ok r) :
    ∃ v, r.outcome = .returns v ∧ SetterResult v := by
  have lookup : catalog.lookup 302 = some (.returning fun a => growingStacks (Prlimit64.execute (.decode a))) := rfl
  obtain ⟨v,last,_,_,body,out,_⟩ := Files.dispatch_return lookup ran
  obtain ⟨_,first,_⟩ := limit_first_pass _ zero input rfl body
  exact ⟨v,out,limit_result _ zero first⟩

end ProvableZdr.Gate.Proof.Sub.ChildExec
