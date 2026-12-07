import ProvableZdr.Gate.Contracts.CallSetup.SlotStores
import ProvableZdr.Gate.Contracts.Launch.ForkReturn

namespace ProvableZdr.Gate.Proof.CallSetup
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

/-- Read the live frame's eight bytes from the current machine at RET. -/
theorem SlotSaved.stackTop_eq {s f} (saved : SlotSaved s f)
    (active : Control.selected s) (top : stackPtr s = f.slot) :
    stackTop s = f.continuation := by
  change memLoad s.external (stackPtr s) 64 = f.continuation
  rw [top]
  apply memLoad_eq_of_memByte (by decide)
  intro i hi
  exact selected_byte active (saved i hi)

/-- Recover all eight PID-1 byte observations from the actual machine word
and the availability of those addresses in its process mapping. -/
theorem SlotSaved.of_word {s f} (active : Control.selected s)
    (available : ∀ i < 8, (Control.gateByte s (f.slot + BitVec.ofNat 64 i).toNat).isSome)
    (word : memLoad s.external f.slot 64 = f.continuation) : SlotSaved s f := by
  intro i hi
  obtain ⟨v,read⟩ := Option.isSome_iff_exists.mp (available i hi)
  have b := selected_byte active read
  rw [← storedByte_memLoad s.external f.slot i (show i < 64 / 8 from hi),word] at b
  exact read.trans (congrArg some b.symm)

end ProvableZdr.Gate.Proof.CallSetup
