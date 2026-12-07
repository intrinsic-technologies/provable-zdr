import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ParentWait

namespace ProvableZdr.Gate.Proof.Sub.ChildExecPath
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls

namespace ParentAction
variable {S : KernelData → Prop}

theorem listLoop {α β : Type} (xs : List α) (b : β) (f : α → β → SysM (ForInStep β))
    (each : ∀ x v, ParentAction S (f x v)) : ParentAction S (forIn xs b f) := by
  induction xs generalizing b with
  | nil => exact ret b
  | cons x xs ih =>
    rw [List.forIn_cons]
    apply bind (each x b)
    rintro (_ | _) <;> first | apply ret | apply ih

theorem rangeLoop {β : Type} (xs : Std.Legacy.Range) (b : β) (f : Nat → β → SysM (ForInStep β))
    (each : ∀ x v, ParentAction S (f x v)) : ParentAction S (forIn xs b f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']; exact listLoop _ b f each

theorem ignoredResult {α : Type} {op : SysM α} (h : ParentAction S op) : ParentAction S (discard op) :=
  bind h (fun _ => ret PUnit.unit)

theorem outcomeErrors (errors : List Errno) : ParentAction S (readErrorAnswer? errors) := by
  unfold readErrorAnswer?
  repeat' first | (apply stop; intro _ _ _ _; nofun) | parent_packet

macro "parent_buffer" : tactic => `(tactic| first
  | with_reducible apply ParentAction.task
  | with_reducible apply ParentAction.curr
  | with_reducible apply ParentAction.space
  | with_reducible apply ParentAction.outcomeErrors
  | with_reducible apply ParentAction.ignoredResult ParentAction.answer
  | with_reducible refine ParentAction.listLoop _ _ _ (fun _ _ => ?_)
  | with_reducible refine ParentAction.rangeLoop _ _ _ (fun _ _ => ?_)
  | parent_packet)

end ParentAction

namespace ParentState
variable {base : KernelData}
local notation "Acts" => ParentAction (ParentState base)

/-- The copy primitive (lean-x86), the body `counted` compares with `.completed`. -/
theorem ended (addr : BitVec 64) (bytes : List UInt8) (count : Nat) (full : Bool) :
    Acts (writeUserBytesEnd addr bytes count full) := by
  have short (n m) : Acts (checkShortCopyFault n m) := by unfold checkShortCopyFault; repeat' parent_packet
  unfold writeUserBytesEnd
  repeat' first
    | (apply ParentAction.put; exact ParentState.copy (by assumption) (by assumption))
    | with_reducible apply short
    | with_reducible apply access
    | with_reducible apply ParentAction.space
    | (with_reducible apply ParentAction.inspect; intro c old)
    | parent_packet

theorem scatterCount (bs : List UserBuffer) (bytes : List UInt8) (count : Nat) :
    Acts (LinuxUser.Syscalls.Files.scatterWithCount bs bytes count) := by
  unfold LinuxUser.Syscalls.Files.scatterWithCount
  repeat' first | with_reducible apply ended | parent_buffer

theorem readBuffers (bs : List UserBuffer) (n : Nat) (fault : Option Nat) :
    Acts (LinuxUser.Syscalls.Files.readBuffers bs n fault) := by
  unfold LinuxUser.Syscalls.Files.readBuffers
  repeat' first | with_reducible apply access | parent_buffer

end ParentState
end ProvableZdr.Gate.Proof.Sub.ChildExecPath
