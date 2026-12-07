import ProvableZdr.Gate.Proof.Sub.KfSigkill.ResumeOuter

/-! # Handlers emit no exit event: the walk

`EvSafe op` (`ResumeOuter.lean`): `op` appends no `Event.exit`. Only the notify stage of
`Exit.advance` appends one (`finishProcess`, lean-x86 `Syscalls/Exit.lean:340`); a handler stages an
exit and never runs that stage, except `exit` (60, not permitted) and `exit_group` (231, excluded).
Here: the combinators and the dispatch (`Syscalls.execute` keeps the handler's events,
`Cleanup.OpenEvents.dispatch_outcome_events`). -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.VM Walk
open Contracts.Reply.HandlerEvents

/-- No permitted handler except `exit_group` (231) emits an exit event. -/
def HandlerExitFree : Prop := ∀ {h s w answers t r} (call : KernelData.PendingSyscall s.external t),
  Invariant installed h s w → MachineInv s → s.external.pendingSyscall? t = some call →
  (Engine.syscallNumber call.entry.context).toNat ≠ 231 →
  Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
    (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r → NoExits r.events

theorem NoExits.nil : NoExits [] := by intro _ _; simp

namespace EvSafe

theorem ret {α : Type} (x : α) : EvSafe (pure x : SysM α) := keeps (keepPure x)

theorem stop {α : Type} (e : Stop) : EvSafe (throw e : SysM α) := keeps (keepThrow e)

theorem getState : EvSafe (get : SysM Context) := keeps keepGet

theorem answer : EvSafe readAnswer := keeps keepAnswer

theorem branch (c : Prop) [Decidable c] {α : Type} {yes no : SysM α} (left : EvSafe yes) (right : EvSafe no) :
    EvSafe (if c then yes else no) := by
  split <;> assumption

theorem modifyKeep (f : Context → Context) (same : ∀ x, (f x).events = x.events) :
    EvSafe (modify f : SysM Unit) := keeps (keepModify f same)

/-- Appending a list with no exit event. -/
theorem emitting (f : Context → Context) (more : Context → List Event)
    (shape : ∀ x, (f x).events = x.events ++ more x) (clean : ∀ x, NoExits (more x)) :
    EvSafe (modify f : SysM Unit) := by
  rintro ctx v last ⟨⟩ old
  change NoExits (f ctx).events
  rw [shape]
  exact old.append (clean ctx)

theorem mapped {α β : Type} (f : α → β) {a : SysM α} (h : EvSafe a) : EvSafe (f <$> a) := by
  intro c v last ran old
  rw [StateT.run_map] at ran
  cases r : a.run c with
  | error err => rw [r] at ran; cases ran
  | ok pair => obtain ⟨x,mid⟩ := pair; rw [r] at ran; cases ran; exact h r old

theorem loop {α β : Type} (xs : List α) (z : β)
    (f : α → β → SysM (ForInStep β)) (each : ∀ x a, EvSafe (f x a)) : EvSafe (forIn xs z f) := by
  induction xs generalizing z with
  | nil => exact ret z
  | cons x xs ih =>
    rw [List.forIn_cons]
    apply seq (each x z)
    rintro (_ | _) <;> first | exact ret _ | exact ih _

theorem range {β : Type} (r : Std.Legacy.Range) (z : β)
    (f : Nat → β → SysM (ForInStep β)) (each : ∀ i a, EvSafe (f i a)) : EvSafe (forIn r z f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']; exact loop _ z f each

theorem growing {α : Type} {op : SysM α} (initial : EvSafe op) : EvSafe (growingStacks op) := by
  intro ctx v last ran old
  unfold growingStacks at ran
  dsimp only [StateT.run] at ran
  generalize hf : ctx.answers.length + 1 = fuel at ran
  generalize hk : ctx.kernel = k at ran
  generalize ha : ctx.answers = ans at ran
  clear hf hk ha
  induction fuel generalizing k ans with
  | zero => contradiction
  | succ fuel ih =>
    conv at ran => lhs; whnf
    split at ran
    · dsimp only at ran
      split at ran <;> first | exact ih _ _ ran | contradiction
    · rename_i value mid ok
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj ran)
      exact initial (ctx := ⟨k,ans,ctx.events,some [],ctx.cpu⟩) (last := mid) ok old
    · contradiction

theorem returning (body : RawArguments → SysM (BitVec 64)) (raw : RawArguments) (h : EvSafe (body raw)) :
    EvSafe (Handler.returning body raw) := by
  unfold Handler.returning
  exact mapped _ h

end EvSafe

/-- A handler's events through the dispatch and the driver sweep. -/
theorem execute_noExits {k : KernelData} {nr raw answers cpu r} {handler : Handler}
    (which : catalog.lookup nr = some handler) (body : EvSafe (handler raw))
    (ran : Syscalls.execute k nr raw answers cpu = .ok r) : NoExits r.events := by
  obtain ⟨last, run, events⟩ := Cleanup.OpenEvents.dispatch_outcome_events which ran
  rw [events]
  exact body run NoExits.nil

/-- The structural steps of an `EvSafe` walk. -/
macro "ev_walk" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact ProvableZdr.Gate.Proof.KfSigkill.EvSafe.getState
  | with_reducible exact ProvableZdr.Gate.Proof.KfSigkill.EvSafe.answer
  | with_reducible apply ProvableZdr.Gate.Proof.KfSigkill.EvSafe.ret
  | with_reducible apply ProvableZdr.Gate.Proof.KfSigkill.EvSafe.stop
  | with_reducible apply ProvableZdr.Gate.Proof.KfSigkill.EvSafe.branch
  | with_reducible refine ProvableZdr.Gate.Proof.KfSigkill.EvSafe.seq ?_ (fun _ => ?_)
  | with_reducible refine ProvableZdr.Gate.Proof.KfSigkill.EvSafe.loop _ _ _ (fun _ _ => ?_)
  | with_reducible refine ProvableZdr.Gate.Proof.KfSigkill.EvSafe.range _ _ _ (fun _ _ => ?_)
  | (with_reducible apply ProvableZdr.Gate.Proof.KfSigkill.EvSafe.modifyKeep; intro; rfl)
  | split)

end ProvableZdr.Gate.Proof.KfSigkill
