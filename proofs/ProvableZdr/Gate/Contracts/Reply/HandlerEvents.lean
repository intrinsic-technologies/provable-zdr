import ProvableZdr.Gate.Contracts.Cleanup.OpenEvents
import ProvableZdr.Gate.Contracts.Cleanup.ReturnValue
import ProvableZdr.Gate.Contracts.Attempt.Wait

namespace ProvableZdr.Gate.Contracts.Reply.HandlerEvents
open Spec Spec.Gate Proof LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files

def KeepsEvents {α : Type} (op : SysM α) : Prop :=
  ∀ {ctx v last}, op.run ctx = .ok (v, last) → last.events = ctx.events

theorem keepBind {α β : Type} {x : SysM α} {f : α → SysM β}
    (p : KeepsEvents x) (q : ∀ a, KeepsEvents (f a)) : KeepsEvents (x >>= f) := by
  intro ctx v last ran
  obtain ⟨a,mid,first,second⟩ := Attempt.run_bind_ok ran
  exact (q a second).trans (p first)

theorem keepPure {α : Type} (x : α) : KeepsEvents (pure x) := by
  intro ctx v last ran; cases ran; rfl

theorem keepThrow {α : Type} (stop : Stop) : KeepsEvents (throw stop : SysM α) := by
  intro ctx v last ran; cases ran

theorem keepGet : KeepsEvents (get : SysM Context) := by
  intro ctx v last ran; cases ran; rfl

theorem keepModify (f : Context → Context) (same : ∀ x, (f x).events = x.events) :
    KeepsEvents (modify f : SysM Unit) := by
  intro ctx v last ran; cases ran; exact same ctx

theorem keepAnswer : KeepsEvents readAnswer := by
  rintro ⟨k,ans,log,failed,cpu⟩ v last ran
  cases ans <;> cases ran <;> rfl

macro "handler_event_step" : tactic => `(tactic| first
  | apply keepPure
  | apply keepThrow
  | apply keepGet
  | apply keepAnswer
  | (apply keepModify; intro; rfl)
  | (apply keepBind <;> try intro)
  | (dsimp only)
  | split)

theorem keepStack (task : Task) (access : AddressSpace.Access) (addr len : Nat) :
    KeepsEvents ((privconst% LinuxUser.Syscalls.Monad LinuxUser.Syscalls.checkStackGrowthFor) task access addr len) := by
  rw [Attempt.checkStackGrowthFor_def]
  unfold readSucceedsOr
  repeat' handler_event_step

theorem keepGrowing {α : Type} {op : SysM α} (initial : KeepsEvents op) :
    KeepsEvents (growingStacks op) := by
  intro ctx v last ran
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
      exact initial (ctx := ⟨k,ans,ctx.events,some [],ctx.cpu⟩) (last := mid) ok
    · contradiction

theorem returning_reply_events {s u es nr answers args} {r : Result}
    {body : RawArguments → SysM (BitVec 64)}
    (quiet : ∀ t, r.kernel.task? pid1 = some t → t.signalPending = false)
    (route : catalog.lookup nr = some (Handler.returning body)) (keep : KeepsEvents (body args))
    (ran : Syscalls.execute s.external nr args answers (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s pid1 r = .next u es) : es = [] := by
  obtain ⟨last,handler,events⟩ := Cleanup.OpenEvents.dispatch_outcome_events route ran
  unfold Handler.returning at handler
  rw [StateT.run_map] at handler
  cases run : (body args).run ⟨s.external,answers,[],none,Engine.cpuInfo P⟩ with
  | error err => rw [run] at handler; contradiction
  | ok pair =>
    obtain ⟨v,mid⟩ := pair
    rw [run] at handler
    obtain ⟨out,rfl⟩ := Prod.mk.inj (Except.ok.inj handler)
    exact (Cleanup.completed_reply_value out.symm quiet done_).2.2.1.trans (events.trans (keep run))

theorem keepAccess (access : AddressSpace.Access) (addr len : Nat) :
    KeepsEvents (checkUserAccess access addr len) := by
  unfold checkUserAccess checkUserAccessFor
  repeat' first
    | apply keepStack
    | handler_event_step

theorem keepSpace : KeepsEvents getAddressSpace := by
  unfold getAddressSpace
  repeat' handler_event_step

theorem keepShort (n m : Nat) : KeepsEvents (checkShortCopyFault n m) := by
  unfold checkShortCopyFault
  repeat' handler_event_step

theorem keepEffect (x : Effect) : KeepsEvents (applyEffect x) := by
  intro ctx v last ran
  cases ran
  rfl

theorem keepWrite (addr bytes full) : KeepsEvents (writeUserBytes addr bytes full) := by
  have counted (n) : KeepsEvents (writeUserBytesWithCount addr bytes n full) := by
    unfold writeUserBytesWithCount writeUserBytesEnd
    repeat' first
      | apply keepAccess
      | apply keepSpace
      | apply keepShort
      | handler_event_step
  unfold writeUserBytes
  repeat' first | apply counted | handler_event_step

end ProvableZdr.Gate.Contracts.Reply.HandlerEvents
