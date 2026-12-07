import ProvableZdr.Gate.Contracts.CallSetup.ReturnSlots
import ProvableZdr.Gate.Contracts.CallSetup.View

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs X86.UserProcess

private theorem mapping_of_gateByte {s : KernelState} {a : Nat} {b : UInt8}
    (current : s.external.current = some pid1) (observed : Control.gateByte s a = some b) :
    a < 2^47 - 4096 ∧ ∃ map, (LinuxUserProofs.Memory.space s.external).mappingAt? a = some map ∧
      map.pagePermissions.allows .read = true := by
  unfold Control.gateByte at observed
  cases found : s.external.task? pid1 with
  | none => simp [found] at observed
  | some task =>
    cases mapped : s.external.space? task.space with
    | none => simp [found,mapped] at observed
    | some space =>
      have vm : LinuxUserProofs.Memory.space s.external = space := by
        simp [LinuxUserProofs.Memory.space,KernelData.currentSpace?,KernelData.currentTask?,current,found,mapped]
      cases low : AddressSpace.isUserAddress a with
      | false => simp [found,low] at observed
      | true =>
        simp only [found,mapped,low,bind,Option.bind,↓reduceIte] at observed
        obtain ⟨m,entry,perm,_⟩ := mapping_of_readByte observed
        exact ⟨of_decide_eq_true low,m,vm ▸ entry,perm⟩

/-- The observed eight return bytes themselves establish the full x86 read
guard in the selected task. This uses the mapping in the current state. -/
theorem SlotSaved.readable {s f} (saved : SlotSaved s f) (current : s.external.current = some pid1) :
    Readable s.external f.slot 8 := by
  have head := (mapping_of_gateByte current (saved 0 (by decide))).1
  change (f.slot + 0#64).toNat < 2^47 - 4096 at head
  rw [BitVec.add_zero f.slot] at head
  refine ⟨by change f.slot.toNat + 8 ≤ 2^47; omega,?_⟩
  intro j hj
  obtain ⟨_,m,located,perm⟩ := mapping_of_gateByte current (saved j hj)
  have offset : (f.slot + BitVec.ofNat 64 j).toNat = f.slot.toNat + j := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show j < 2^64 by omega),Nat.mod_eq_of_lt (by omega)]
  exact ⟨m,offset ▸ located,perm⟩

end ProvableZdr.Gate.Proof.CallSetup
