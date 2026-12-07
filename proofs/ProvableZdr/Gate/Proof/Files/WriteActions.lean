import ProvableZdr.Gate.Proof.Files.WriteMetadata

namespace ProvableZdr.Gate.Proof.Files.WriteActions
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files

/-- Filesystem and backing come from the same kernel at each packet boundary. -/
abbrev FileProperty := FileSystem → BackingStore → Prop

abbrev holdsAt (property : FileProperty) (k : KernelData) := property k.fileSystem k.backing

/-- A successful packet or check preserves the given kernel property. -/
def KernelKeeps (property : KernelData → Prop) {α : Type} (act : SysM α) : Prop :=
  ∀ {ctx next value}, property ctx.kernel → act.run ctx = .ok (value,next) → property next.kernel

abbrev Keeps (property : FileProperty) {α : Type} (act : SysM α) := KernelKeeps (holdsAt property) act

namespace KernelKeeps
variable {base : KernelData → Prop}

theorem ret {α} (x : α) : KernelKeeps base (pure x) := by
  rintro _ _ _ pre ⟨⟩; exact pre

theorem stop {α} (err : Stop) : KernelKeeps base (throw err : SysM α) := by
  rintro _ _ _ _ ⟨⟩

theorem seq {α β} {act : SysM α} {f : α → SysM β}
    (one : KernelKeeps base act) (two : ∀ v, KernelKeeps base (f v)) : KernelKeeps base (act >>= f) := by
  intro ctx next value pre ok
  rw [StateT.run_bind] at ok
  cases ran : act.run ctx with
  | error err => rw [ran] at ok; contradiction
  | ok p => obtain ⟨v,mid⟩ := p; rw [ran] at ok; exact two v (one pre ran) ok

theorem branch (c : Prop) [Decidable c] {α} (yes no : SysM α) (left : KernelKeeps base yes)
    (right : KernelKeeps base no) : KernelKeeps base (if c then yes else no) := by split <;> assumption

theorem getState : KernelKeeps base (get : SysM Context) := by rintro _ _ _ pre ⟨⟩; exact pre

theorem answer : KernelKeeps base readAnswer := by
  rintro ⟨k,answers,events,failed,cpu⟩ _ _ eq ran
  cases answers <;> cases ran; exact eq

theorem peek : KernelKeeps base peekAnswer? := by
  rintro _ _ _ pre ⟨⟩; exact pre

theorem discarded {α} {act : SysM α} (keeps : KernelKeeps base act) : KernelKeeps base (discard act) :=
  show KernelKeeps base (act >>= fun _ => pure ()) from seq keeps (fun _ => ret ())

/-- The new pin reads an optional answer with `readIfNext` and `peekError?`. -/
theorem readIf (a : Answer) : KernelKeeps base (readIfNext a) := by
  unfold readIfNext
  refine seq peek (fun _ => ?_)
  split
  · exact ret _
  · exact seq (discarded answer) (fun _ => ret _)

theorem peekError : KernelKeeps base peekError? := by
  unfold peekError?
  refine seq peek (fun v => ?_)
  split <;> exact ret _

local macro "basic_step" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact getState
  | with_reducible exact answer
  | with_reducible exact peek
  | with_reducible exact peekError
  | with_reducible apply readIf
  | with_reducible apply ret
  | with_reducible apply stop
  | with_reducible apply branch
  | with_reducible refine seq ?_ (fun _ => ?_)
  | split)

theorem succeeds (err) : KernelKeeps base (readSucceedsOr err) := by
  unfold readSucceedsOr
  repeat' basic_step

theorem task : KernelKeeps base getCurrentTask := by unfold getCurrentTask; repeat' basic_step
theorem process : KernelKeeps base getProcess := by unfold getProcess; repeat' basic_step
theorem current : KernelKeeps base getCurrent := by unfold getCurrent; repeat' basic_step

theorem required {α} (r : Recorded α) (fact) : KernelKeeps base (r.require fact) := by
  unfold Recorded.require liftRequire
  repeat' basic_step

theorem limit (res) : KernelKeeps base (resourceLimit res) := by
  unfold resourceLimit Recorded.require liftRequire
  repeat' first | exact process | basic_step

theorem access (kind addr count) : KernelKeeps base (checkUserAccess kind addr count) := by
  unfold checkUserAccess checkUserAccessFor
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Monad `LinuxUser.Syscalls.checkStackGrowthFor))))
  repeat' first
    | exact task
    | apply succeeds
    | (rintro _ _ _ pre ⟨⟩; exact pre)
    | basic_step

section FileSignal
variable {fileProperty : FileProperty}

private theorem signal_queue (tid info) : Keeps fileProperty (SendSignal.queue tid info) := by
  rintro _ _ _ pre ⟨⟩; exact pre

private theorem signal_prepare (tid receiver) : Keeps fileProperty (SendSignal.prepare tid receiver Signal.SIGXFSZ Signal.SI_USER) := by
  unfold SendSignal.prepare SendSignal.discardInitStop
  simp only [show (Signal.SIGXFSZ != Signal.SIGSTOP) = true by decide, Bool.true_or,ite_true]
  unfold SendSignal.action SendSignal.ignored SendSignal.queueEntry SendSignal.QueueAllocation.read
  repeat' first | exact task | exact process | apply required | apply succeeds | basic_step

theorem file_size_signal : Keeps fileProperty SendSignal.sendFileSizeSignal := by
  unfold SendSignal.sendFileSizeSignal
  repeat' first | apply signal_prepare | apply signal_queue | exact task | exact current | basic_step

end FileSignal

private theorem ceiling (md) : KernelKeeps base (WriteError.readBeforeSizeCeiling md) := by
  unfold WriteError.readBeforeSizeCeiling WriteError.read
  repeat' basic_step

private theorem at_limit (signal : KernelKeeps base SendSignal.sendFileSizeSignal) (md) : KernelKeeps base (WriteError.readAtFileSizeLimit md) := by
  unfold WriteError.readAtFileSizeLimit failAtFileSizeLimit
  repeat' first | exact signal | apply ceiling | basic_step

theorem size_refusal_with (signal : KernelKeeps base SendSignal.sendFileSizeSignal) (md opened lim pos request) : KernelKeeps base (limitRefusal? md opened lim pos request) := by
  unfold limitRefusal?
  repeat' first | apply at_limit signal | apply ceiling | basic_step

theorem before_seal (md changed) : KernelKeeps base (WriteError.readBeforeSeal md changed) := by
  unfold WriteError.readBeforeSeal
  repeat' basic_step

theorem holds (r : Recorded Bool) (fact) : KernelKeeps base (r.requireHolds fact) := by
  unfold Recorded.requireHolds liftRequire
  repeat' basic_step

theorem effect {e : LinuxUser.Syscalls.Effect} (same : base e.kernel) : KernelKeeps base (applyEffect e) := by
  rintro _ _ _ pre ⟨⟩; exact same

end KernelKeeps

variable {base : FileProperty}

theorem ret {α} (x : α) : Keeps base (pure x) :=
  KernelKeeps.ret x

theorem seq {α β} {act : SysM α} {f : α → SysM β}
    (one : Keeps base act) (two : ∀ v, Keeps base (f v)) : Keeps base (act >>= f) :=
  KernelKeeps.seq one two

theorem branch (c : Prop) [Decidable c] {α} (yes no : SysM α) (left : Keeps base yes)
    (right : Keeps base no) : Keeps base (if c then yes else no) :=
  KernelKeeps.branch c yes no left right

theorem task : Keeps base getCurrentTask :=
  KernelKeeps.task

end ProvableZdr.Gate.Proof.Files.WriteActions
