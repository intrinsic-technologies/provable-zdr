import ProvableZdr.Gate.Proof.Sub.KfSigkill.EvScalar
import ProvableZdr.Gate.LinuxLemmas.Close

/-! # `EvSafe` walks of emitting handlers

`ev_step`: the structural steps of an `EvSafe` walk, with the `KeepsEvents` leaves of `keep_walk`.
`EvSafe.lift`: a lifted `Except` step whose value is known (`let (result, events) ← liftM …`, then
the events are appended). -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs Walk
open Contracts.Reply.HandlerEvents

/-- A lifted step, with the value it produced. -/
theorem EvSafe.lift {α β : Type} (t : Except Stop α) (f : α → SysM β) (h : ∀ x, t = .ok x → EvSafe (f x)) :
    EvSafe (liftM t >>= f) := by
  intro ctx v last ran old
  cases ht : t with
  | error e =>
    subst ht
    simp only [liftM,monadLift,MonadLift.monadLift,StateT.run_bind,StateT.run_lift,Bind.bind,Except.bind] at ran
    cases ran
  | ok x =>
    subst ht
    simp only [liftM,monadLift,MonadLift.monadLift,StateT.run_bind,StateT.run_lift,Bind.bind,Except.bind,
      Pure.pure,Except.pure] at ran
    exact h x rfl ran old

/-- Append a list with no exit event. -/
theorem EvSafe.append (es : List Event) (clean : NoExits es) :
    EvSafe (modify fun ctx => { ctx with events := ctx.events ++ es } : SysM Unit) :=
  EvSafe.emitting _ (fun _ => es) (fun _ => rfl) (fun _ => clean)

/-- `growingStacks` keeps a kernel site and appends no exit when its body does under the site. -/
theorem EvSafe.growingAt {α : Type} {op : SysM α} (site : KernelData → Prop)
    (grow : ∀ k id start count perm kind, site k → site (StackGrowth.grow k id start count perm kind))
    (body : ∀ {ctx v last}, site ctx.kernel → op.run ctx = .ok (v,last) → NoExits ctx.events → NoExits last.events)
    {ctx v last} (start : site ctx.kernel) (ran : (growingStacks op).run ctx = .ok (v,last))
    (old : NoExits ctx.events) : NoExits last.events := by
  unfold growingStacks at ran
  dsimp only [StateT.run] at ran
  generalize hf : ctx.answers.length + 1 = fuel at ran
  generalize hk : ctx.kernel = k at ran start
  generalize ha : ctx.answers = ans at ran
  clear hf hk ha
  induction fuel generalizing k ans with
  | zero => contradiction
  | succ fuel ih =>
    conv at ran => lhs; whnf
    split at ran
    · dsimp only at ran
      split at ran <;> first | exact ih _ (grow _ _ _ _ _ _ start) _ ran | contradiction
    · rename_i value mid ok
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj ran)
      exact body (ctx := ⟨k,ans,ctx.events,some [],ctx.cpu⟩) (last := mid) start ok old
    · contradiction

/-- One `KeepsEvents` leaf. -/
macro "keep_leaf" : tactic => `(tactic| first
  | with_reducible apply keepAccess
  | with_reducible apply keepSpace
  | with_reducible apply keepShort
  | with_reducible apply keepWrite
  | with_reducible apply keepEffect
  | with_reducible apply keepStack
  | with_reducible apply Contracts.Reply.TransferEvents.blocking
  | with_reducible apply Contracts.Reply.TransferEvents.counted
  | with_reducible exact keepGet
  | with_reducible exact keepAnswer
  | (with_reducible apply keepModify; intro; rfl))

/-- The steps of an `EvSafe` walk. -/
macro "ev_step" : tactic => `(tactic| first
  | (with_reducible apply EvSafe.keeps; keep_leaf)
  | (unfold getCurrentTask)
  | (unfold getCurrent)
  | (unfold getProcess)
  | (unfold getFileTable)
  | (unfold getFsContext)
  | (unfold getAddressSpace)
  | (unfold getSyscallEntry)
  | (unfold modifyKernel)
  | (unfold setKernel)
  | (unfold modifyCurrentTask)
  | (unfold LinuxUser.Syscalls.Files.descriptorContext?)
  | (unfold LinuxUser.Syscalls.Files.fileContext?)
  | (unfold LinuxUser.Syscalls.Files.retainCapacity)
  | (unfold LinuxUser.Syscalls.Files.DescriptorReservationChoice.read)
  | (unfold readErrorAnswer?)
  | (unfold Recorded.require)
  | (unfold Recorded.requireHolds)
  | (unfold liftRequire)
  | (unfold readSucceedsOr)
  | (unfold LinuxUser.Syscalls.Files.resourceLimit)
  | (unfold readUserBytes)
  | (unfold LinuxUser.Syscalls.Files.deviceNodeGap)
  | with_reducible apply EvSafe.ret
  | with_reducible apply EvSafe.stop
  | with_reducible exact EvSafe.getState
  | with_reducible exact EvSafe.answer
  | (with_reducible apply EvSafe.modifyKeep; intro; rfl)
  | with_reducible apply EvSafe.branch
  | with_reducible apply EvSafe.growing
  | with_reducible refine EvSafe.seq ?_ (fun _ => ?_)
  | with_reducible apply EvSafe.mapped
  | with_reducible refine EvSafe.loop _ _ _ (fun _ _ => ?_)
  | with_reducible refine EvSafe.range _ _ _ (fun _ _ => ?_)
  | (dsimp only)
  | split)

end ProvableZdr.Gate.Proof.KfSigkill
