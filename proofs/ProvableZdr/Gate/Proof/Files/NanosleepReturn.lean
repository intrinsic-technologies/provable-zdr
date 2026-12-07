import ProvableZdr.Gate.Proof.Files.ClockReturn
import ProvableZdr.Gate.Proof.Files.BlockedReply
import ProvableZdr.Gate.Contracts.Sink.ReplyOutcome
import ProvableZdr.Gate.Contracts.Sink.Growth

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Time
open WriteActions.KernelKeeps

namespace NanosleepReturn

local macro "sleep_step" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact task
  | with_reducible exact current
  | with_reducible exact getState
  | with_reducible apply succeeds
  | with_reducible apply access
  | with_reducible apply ret
  | with_reducible apply stop
  | with_reducible apply branch
  | with_reducible refine seq ?_ (fun _ => ?_)
  | split)

private theorem bytes {S : KernelData → Prop} (addr size) : WriteActions.KernelKeeps S (readUserBytes addr size) := by
  have space : WriteActions.KernelKeeps S getAddressSpace := by unfold getAddressSpace; repeat' sleep_step
  unfold readUserBytes
  repeat' first | with_reducible exact space | sleep_step

theorem body_preserves {S : KernelData → Prop} (args : Nanosleep.Arguments)
    (park : ∀ reason, WriteActions.KernelKeeps S (block reason))
    (reset : WriteActions.KernelKeeps S (modifyCurrentTask fun t => {t with restartBlock := none}))
    (timeState : ∀ {k : KernelData}, S k → ∀ now, S {k with time := now}) :
    WriteActions.KernelKeeps S (Nanosleep.execute args) := by
  have clock (id : Int) (abs : Bool) : WriteActions.KernelKeeps S
      ((privconst% LinuxUser.Syscalls.Time.Nanosleep LinuxUser.Syscalls.Time.Nanosleep.timerClock) id abs) := by
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Time.Nanosleep `LinuxUser.Syscalls.Time.Nanosleep.timerClock))))
    repeat' sleep_step
  have stamp (ptr) : WriteActions.KernelKeeps S (readUserTimeSpec ptr) := by
    unfold readUserTimeSpec
    repeat' first | with_reducible apply bytes | sleep_step
  have time (c) : WriteActions.KernelKeeps S (Time.readTime c) := by
    intro ctx last v prior ran
    obtain ⟨_,eq⟩ := Contracts.Sink.read_time_kernel ran
    exact eq ▸ timeState prior _
  have deadline (c ticks) : WriteActions.KernelKeeps S (Time.deadlineIn c ticks) := by
    unfold Time.deadlineIn
    repeat' first | with_reducible apply time | sleep_step
  unfold Nanosleep.execute
  repeat' first
    | with_reducible apply clock
    | with_reducible apply stamp
    | with_reducible apply deadline
    | with_reducible apply park
    | with_reducible exact reset
    | sleep_step

end NanosleepReturn

end ProvableZdr.Gate.Proof.Files
