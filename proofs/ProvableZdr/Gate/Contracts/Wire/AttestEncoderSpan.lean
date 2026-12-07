import ProvableZdr.Gate.Contracts.Wire.AttestStoreLookup
import ProvableZdr.Gate.Contracts.Wire.AttestRecordHistory

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof Proof.CallSetup LinuxUser LinuxUserProofs CryptoBridge X86Proofs

/-- Machine evidence that the named region survives the interval between two
indexed cuts. A syscall can change the task phase while retaining its VM. -/
inductive AttestUnwritten (base count : Nat) : List Edge → KernelState → List Edge → KernelState → Prop where
  | nil {h s} : AttestUnwritten base count h s h s
  | tables {h s} {e : Edge} :
    e.before = s →
    (e.after.external.task? pid1).map Task.space = (s.external.task? pid1).map Task.space →
    e.after.external.spaces = s.external.spaces → e.after.external.backing = s.external.backing →
    AttestUnwritten base count h s (h ++ [e]) e.after
  | stores {h s i} {e : Edge} :
    e.before = s → e.decision = .run i → Control.MachineControl h s → Control.selected s →
    e.after.external = {s.external with backing := Cleanup.applyByteStores (LinuxUserProofs.Memory.space s.external) s.external.backing (pid1Stores s i)} →
    (∀ x ∈ pid1Stores s i, x.1 < base ∨ base+count ≤ x.1) →
    AttestUnwritten base count h s (h ++ [e]) e.after
  | append {h s mid u last t} :
    AttestUnwritten base count h s mid u → AttestUnwritten base count mid u last t →
    AttestUnwritten base count h s last t

theorem AttestUnwritten.byte {base n h s last t} (steps : AttestUnwritten base n h s last t)
    (j : Fin n) : Control.gateByte t (base+j.val) = Control.gateByte s (base+j.val) := by
  induction steps with
  | nil => rfl
  | @tables h k e before task spaces back =>
    have space (u : KernelState) : Control.gateByte u (base+j.val) =
        (((u.external.task? pid1).map Task.space).bind u.external.space?).bind
          (fun sp => if AddressSpace.isUserAddress (base+j.val) then
            sp.readByte? u.external.backing .read (base+j.val) else none) := by
      cases found : u.external.task? pid1 <;> simp [Control.gateByte,found,bind,Option.bind]
    have maps : e.after.external.space? = k.external.space? := by
      funext a; change e.after.external.spaces.get? a = k.external.spaces.get? a; rw [spaces]
    rw [space e.after,space k,task,back,maps]
  | stores _ _ m active actual apart =>
    apply gateByte_of_store_list m active actual
    intro x member
    rcases apart x member with lo | hi <;> have bound := j.isLt <;> omega
  | append _ _ left right => exact right.trans left

end ProvableZdr.Gate.Contracts.Wire
