import ProvableZdr.Gate.Proof.Sub.KfSigkill.EvWalk
import ProvableZdr.Gate.LinuxLemmas.UserMemory
import ProvableZdr.Gate.LinuxLemmas.Close
import ProvableZdr.Gate.LinuxLemmas.Futex

/-! # Departure releases and exit cleanup emit no exit

`KernelData.releaseDeparted`, installed with `setReleased`, appends only release outputs (vsock
closes, `KernelData.mem_releaseOutputs`). `Exit.cleanup` (the robust-list walk and the clear-child-TID store,
with their futex wakes) keeps the events. -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs Walk
open Contracts.Reply.HandlerEvents

namespace EvDeparted

/-- The events a loop state of `releaseDeparted` carries. -/
class EvOf (α : Type) where
  events : α → List Event

instance : EvOf KernelData := ⟨fun _ => []⟩
instance : EvOf (KernelData × List Event) := ⟨Prod.snd⟩
instance {α : Type} [EvOf α] : EvOf (ForInStep α) :=
  ⟨fun x => match x with | .done a | .yield a => EvOf.events a⟩

/-- Release outputs are vsock closes (`KernelData.mem_releaseOutputs`, lean-x86): none is
an exit. -/
theorem outputs (before after : KernelData) : NoExits (KernelData.releaseOutputs before after) := by
  intro pid st mem
  obtain ⟨id, eq, -⟩ := KernelData.mem_releaseOutputs mem
  cases eq

/-- `setReleased` appends release outputs only (lean-x86). -/
theorem setReleased (kernel : KernelData) : EvSafe (LinuxUser.Syscalls.setReleased kernel) := by
  intro ctx v last ran old
  rw [Syscalls.setReleased_run] at ran
  cases ran
  exact NoExits.append old (outputs _ _)

end EvDeparted

namespace EvCleanup

local macro "futex_unfold " name:ident : tactic =>
  `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Futex name.getId.eraseMacroScopes)))

local macro "exit_unfold " name:ident : tactic =>
  `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Exit name.getId.eraseMacroScopes)))

local macro "mem_walk" : tactic => `(tactic| first
  | (unfold readUser32)
  | (unfold readUser64)
  | (unfold writeUser32)
  | (unfold_writeUserScalar)
  | (unfold LinuxUser.Syscalls.failStore)
  | keep_walk)

theorem wakeAt (address : BitVec 64) : KeepsEvents (Futex.wakeAt address) := by
  have choice (eligible : List Tid) (count : Nat) : KeepsEvents (Futex.WaiterChoice.read eligible count) :=
    fun ran => LinuxLemmas.Futex.waiterChoice_events ran
  have kernelWake : KeepsEvents Futex.KernelWakeChoice.read :=
    fun ran => LinuxLemmas.Futex.kernelWakeChoice_events ran
  unfold Futex.wakeAt
  repeat' first
    | (futex_unfold LinuxUser.Syscalls.Futex.checkBacking)
    | (unfold Futex.wake)
    | with_reducible exact choice _ _
    | with_reducible exact kernelWake
    | keep_walk

theorem handleDeath (caller address pi pending) : KeepsEvents
    ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.handleDeath) caller address pi pending) := by
  exit_unfold LinuxUser.Syscalls.Exit.handleDeath
  repeat' first
    | with_reducible apply wakeAt
    | mem_walk

theorem walk (caller head offset pending fuel tagged) : KeepsEvents
    ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.walk) caller head offset pending fuel tagged) := by
  induction fuel generalizing tagged with
  | zero =>
    exit_unfold LinuxUser.Syscalls.Exit.walk
    exact keepPure _
  | succ fuel ih =>
    exit_unfold LinuxUser.Syscalls.Exit.walk
    repeat' first
      | with_reducible apply ih
      | with_reducible apply handleDeath
      | mem_walk

theorem cleanup (tid : Tid) (task : Task) (shared : Bool) : KeepsEvents (Exit.cleanup tid task shared) := by
  unfold Exit.cleanup
  repeat' first
    | (unfold Exit.robustCleanup)
    | (unfold Exit.clearChildTid)
    | with_reducible apply walk
    | with_reducible apply handleDeath
    | with_reducible apply wakeAt
    | mem_walk

end EvCleanup

end ProvableZdr.Gate.Proof.KfSigkill
