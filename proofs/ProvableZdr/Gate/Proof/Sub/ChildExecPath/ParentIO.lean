import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ParentAction
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ParentState
import ProvableZdr.Gate.LinuxLemmas.UserMemory

namespace ProvableZdr.Gate.Proof.Sub.ChildExecPath
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls

namespace ParentAction
variable {S : KernelData → Prop}

theorem invariant (reason : String) {α : Type} : ParentAction S (throw (.invariant reason) : SysM α) :=
  of_noGrowth (Files.WriteActions.KernelKeeps.stop _) (Files.NoGrowth.invariant reason)

theorem requires {α : Type} (fact : Recorded α) (ref : MissingFact) : ParentAction S (fact.require ref) :=
  of_noGrowth (Files.WriteActions.KernelKeeps.required fact ref)
    ((privconst% ProvableZdr.Gate.Proof.Files.WriteBufferChecks ProvableZdr.Gate.Proof.Files.WriteBufferChecks.system_fact) fact ref)

theorem changed (edit : KernelData → KernelData) (keep : ∀ k, S k → S (edit k)) :
    ParentAction S (modifyKernel edit) :=
  of_noGrowth (by rintro c _ _ h ⟨⟩; exact keep c.kernel h) (by rintro _ _ _ _ _ ⟨⟩)

theorem effect (e : LinuxUser.Syscalls.Effect) (saved : S e.kernel) : ParentAction S (applyEffect e) :=
  of_noGrowth (Files.WriteActions.KernelKeeps.effect saved) (by rintro _ _ _ _ _ ⟨⟩)

/-- Lift exact task and table lookups, pure results and call-error branches. -/
macro "parent_packet" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible apply ParentAction.getState
  | with_reducible apply ParentAction.answer
  | with_reducible apply ParentAction.succeeds
  | with_reducible apply ParentAction.requires
  | with_reducible apply ParentAction.ret
  | with_reducible apply ParentAction.invalid
  | with_reducible apply ParentAction.gap
  | with_reducible apply ParentAction.invariant
  | with_reducible refine ParentAction.bind ?_ (fun _ => ?_)
  | split)

theorem space : ParentAction S getAddressSpace := by unfold getAddressSpace Stop.currentSpaceMissing; repeat' parent_packet
theorem task : ParentAction S getCurrentTask := by unfold getCurrentTask; repeat' parent_packet
theorem curr : ParentAction S getCurrent := by unfold getCurrent; repeat' parent_packet
theorem process : ParentAction S getProcess := by unfold getProcess; repeat' parent_packet
theorem table : ParentAction S getFileTable := by unfold getFileTable; repeat' parent_packet

theorem changeTask (f : Task → Task) (keep : ∀ {k i t}, S k → k.task? i = some t → S (k.setTask i (f t))) :
    ParentAction S (modifyCurrentTask f) := by
  constructor
  · intro c last v h ran
    obtain ⟨i,t,_,found,eq⟩ := run_modifyCurrentTask ran
    exact eq ▸ keep h found
  · have safe : ParentAction (fun _ => True) (modifyCurrentTask f) := by
      unfold modifyCurrentTask
      exact bind curr (fun i => bind task (fun t => changed (fun k => k.setTask i (f t)) (fun _ _ => trivial)))
    intro c id st n rem _ failure
    exact safe.grew trivial failure

end ParentAction

namespace ParentState
variable {base : KernelData}
local notation "Acts" => ParentAction (ParentState base)

theorem access (kind : AddressSpace.Access) (addr n : Nat) : Acts (checkUserAccess kind addr n) :=
  ParentAction.access (fun h => h.caller) kind addr n

theorem read (addr : BitVec 64) (n : Nat) : Acts (readUserBytes addr n) := by
  unfold readUserBytes
  repeat' first | with_reducible apply access | with_reducible apply ParentAction.space | parent_packet

theorem counted (addr : BitVec 64) (bytes : List UInt8) (count : Nat) (full : Bool) :
    Acts (writeUserBytesWithCount addr bytes count full) := by
  have short (n m) : Acts (checkShortCopyFault n m) := by unfold checkShortCopyFault; repeat' parent_packet
  unfold writeUserBytesWithCount writeUserBytesEnd
  repeat' first
    | (apply ParentAction.put; exact ParentState.copy (by assumption) (by assumption))
    | with_reducible apply short
    | with_reducible apply access
    | with_reducible apply ParentAction.space
    | (with_reducible apply ParentAction.inspect; intro c old)
    | parent_packet

theorem write (addr : BitVec 64) (bytes : List UInt8) (full : Bool) : Acts (writeUserBytes addr bytes full) := by
  unfold writeUserBytes
  repeat' first | with_reducible apply counted | parent_packet

theorem scalar (n : Nat) (addr : BitVec 64) (v : BitVec (8*n)) : Acts ((privconst% LinuxUser.Syscalls.UserMemory LinuxUser.Syscalls.writeUserScalar) n addr v) := by
  have fail : Acts (failStore addr n) := ParentAction.changed _ (fun _ h => h.failed addr.toNat n)
  unfold_writeUserScalar
  with_reducible refine ParentAction.bind (access ..) (fun _ => ?_)
  with_reducible apply ParentAction.inspect
  intro c prior
  dsimp only
  split
  · rename_i u stored
    split at stored <;> try contradiction
    repeat' first | with_reducible exact ParentAction.put (prior.copy stored) | with_reducible apply fail | parent_packet
  · exact ParentAction.bind fail (fun _ => ParentAction.ret _)

end ParentState
end ProvableZdr.Gate.Proof.Sub.ChildExecPath
