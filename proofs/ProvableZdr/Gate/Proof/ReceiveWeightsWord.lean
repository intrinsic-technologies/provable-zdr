import ProvableZdr.Gate.Contracts.CallSetup.SlotStores
import ProvableZdr.Gate.Proof.SegmentLayout
import X86Proofs.Program.ReadWrite.Store

namespace ProvableZdr.Gate.Proof.Receive
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs X86.UserProcess

private theorem selected_byte {s : KernelState} {a : BitVec 64} {v : UInt8}
    (active : Control.selected s) (read : Control.gateByte s a.toNat = some v) :
    memByte s.external a = v := by
  unfold Control.gateByte at read
  cases task : s.external.task? pid1 with
  | none => simp [task] at read
  | some t =>
    cases vm : s.external.space? t.space with
    | none => simp [task, vm] at read
    | some sp =>
      have chosen : LinuxUserProofs.Memory.space s.external = sp := by
        simp [LinuxUserProofs.Memory.space, KernelData.currentSpace?, KernelData.currentTask?, active.1, task, vm]
      cases user : AddressSpace.isUserAddress a.toNat with
      | false => simp [task, user] at read
      | true =>
        have bound : a.toNat < 2^47 - BackingStore.pageSize := of_decide_eq_true user
        rw [memByte_kernel _ _ (by unfold LinuxUserProofs.Memory.userLimit; omega), chosen]
        simp only [task, bind, Option.bind, vm, user, ↓reduceIte] at read
        unfold AddressSpace.readByte? at read
        unfold LinuxUserProofs.Memory.byte LinuxUserProofs.Memory.location
        cases res : sp.resolve a.toNat with
        | none => simp [res] at read
        | some loc =>
          rcases loc with ⟨m,p,o⟩
          simp only [Option.map_some]
          simp [res] at read
          exact read.2

/-- Each byte of a machine word read in the mapped gate BSS is available
through PID 1's Linux address-space observation. -/
theorem weights_bss_word_byte {h s} (m : Control.MachineControl h s)
    (active : Control.selected s) (a : BitVec 64) {n : Nat} (word : BitVec n)
    (read : memLoad s.external a n = word) (i : Nat) (bound : i < n / 8)
    (lo : 0x408000 ≤ a.toNat + i) (hi : a.toNat + i < 0x554728) :
    Control.gateByte s (a.toNat + i) = some (storedByte word i) := by
  obtain ⟨ref,_,_⟩ := m.user active
  obtain ⟨v,byte⟩ := Option.isSome_iff_exists.mp
    (m.images.gateBssReadable (Option.get_mem ref.present) lo hi)
  have index : (a + BitVec.ofNat 64 i).toNat = a.toNat + i := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  have actual := selected_byte (a := a + BitVec.ofNat 64 i) active (index.symm ▸ byte)
  rw [← storedByte_memLoad s.external a i bound,read] at actual
  exact byte.trans (congrArg some actual.symm)

end ProvableZdr.Gate.Proof.Receive
