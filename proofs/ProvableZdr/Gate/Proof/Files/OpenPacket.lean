import ProvableZdr.Gate.Proof.Files.OpenExecution

namespace ProvableZdr.Gate.Proof.Files
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files

/-- The error that asks growingStacks to retry is internal to user-memory
access. The choices for a regular-file open never synthesize that error. -/
def NoGrowth {α} (m : SysM α) : Prop := ∀ ctx sid start count rest,
  m.run ctx ≠ .error (.input (.grewStack sid start count rest))

namespace NoGrowth

theorem bind {α β} {body : SysM α} {f : α → SysM β} (first : NoGrowth body)
    (then_ : ∀ v, NoGrowth (f v)) : NoGrowth (body >>= f) := by
  intro ctx sid start count rest ran
  rw [StateT.run_bind] at ran
  cases eq : body.run ctx with
  | error stop => rw [eq] at ran; cases ran; exact first _ _ _ _ _ eq
  | ok pair => obtain ⟨v,mid⟩ := pair; rw [eq] at ran; exact then_ v _ _ _ _ _ ran

theorem pure {α} (x : α) : NoGrowth (Pure.pure x) := fun _ _ _ _ _ h => by cases h
theorem get : NoGrowth (MonadStateOf.get : SysM Context) := fun _ _ _ _ _ h => by cases h
theorem invalid {α} : NoGrowth (throw (.input .invalid) : SysM α) := fun _ _ _ _ _ h => by cases h
theorem missing {α} : NoGrowth (throw (.input .missing) : SysM α) := fun _ _ _ _ _ h => by cases h
theorem gap {α} (msg : String) : NoGrowth (throw (.gap msg) : SysM α) := fun _ _ _ _ _ h => by cases h
theorem invariant {α} (msg : String) : NoGrowth (throw (.invariant msg) : SysM α) := fun _ _ _ _ _ h => by cases h
theorem answer : NoGrowth readAnswer := by
  rintro ⟨k,answers,events,pages,cpu⟩ _ _ _ _ h; cases answers <;> cases h
theorem branch {α} {c : Prop} [Decidable c] {l r : SysM α} (a : NoGrowth l) (b : NoGrowth r) :
    NoGrowth (if c then l else r) := by split <;> assumption
theorem dependent {α} {c : Prop} [Decidable c] {l : c → SysM α} {r : ¬ c → SysM α}
    (a : ∀ h, NoGrowth (l h)) (b : ∀ h, NoGrowth (r h)) :
    NoGrowth (dite c l r) := by split <;> first | apply a | apply b
end NoGrowth

local macro "packet_step" : tactic => `(tactic|
  (try dsimp only) <;> first
  | exact NoGrowth.answer
  | exact NoGrowth.get
  | exact NoGrowth.missing
  | exact NoGrowth.invalid
  | apply NoGrowth.gap
  | apply NoGrowth.invariant
  | apply NoGrowth.pure
  | apply NoGrowth.branch
  | refine NoGrowth.dependent (fun _ => ?_) (fun _ => ?_)
  | refine NoGrowth.bind ?_ (fun _ => ?_)
  | (split))

private theorem packet_tag : NoGrowth Open.FailurePacketTag.read := by
  unfold Open.FailurePacketTag.read
  repeat' packet_step

local macro "decodeTruncation" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `LinuxUser.Syscalls.Files.Open `LinuxUser.Syscalls.Files.Open.Choice.decodeTruncationFailure))
local macro "decodeLookup" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `LinuxUser.Syscalls.Files.Open `LinuxUser.Syscalls.Files.Open.Choice.decodeAfterLookup))

private theorem truncation_packet (k rs req reservation path prepared id md lookup err st) :
    NoGrowth (decodeTruncation k rs req reservation path prepared id md lookup err st) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Files.Open `LinuxUser.Syscalls.Files.Open.Choice.decodeTruncationFailure))))
  repeat' packet_step

set_option maxHeartbeats 2400000 in
private theorem lookup_packet (k rs req reservation path prepared failure) :
    NoGrowth (decodeLookup k rs req reservation path prepared failure) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Files.Open `LinuxUser.Syscalls.Files.Open.Choice.decodeAfterLookup))))
  repeat' first | apply truncation_packet | packet_step

set_option maxHeartbeats 2400000 in
theorem open_choice_no_growth (k rs req) : NoGrowth (Open.Choice.read k rs req) := by
  unfold Open.Choice.read
  repeat' first | apply lookup_packet | exact packet_tag | packet_step

end ProvableZdr.Gate.Proof.Files
