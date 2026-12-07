import ProvableZdr.Gate.Contracts.CallSetup.StoreBytes
import ProvableZdr.Gate.Contracts.CallSetup.CallStack

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs

/-- A return word is witnessed in PID 1's own address space, so it is
observable with the same definition while another task is selected. -/
def SlotSaved (s : KernelState) (f : CallFrame) : Prop :=
  ∀ i < 8, Control.gateByte s (f.slot + BitVec.ofNat 64 i).toNat =
    some (UInt8.ofNat (f.continuation.toNat >>> (8 * i)))

private theorem readByte_stores {sp : AddressSpace} (sep : CryptoBridge.SeparateBacking sp)
    (xs : List (Nat × UInt8)) (back : BackingStore) (addr : Nat)
    (away : ∀ x ∈ xs, x.1 ≠ addr) :
    sp.readByte? (Cleanup.applyByteStores sp back xs) .read addr = sp.readByte? back .read addr := by
  induction xs generalizing back with
  | nil => rfl
  | cons x xs ih =>
    rw [show Cleanup.applyByteStores sp back (x :: xs) =
      Cleanup.applyByteStores sp (LinuxUserProofs.Memory.writeByte sp back x.1 x.2) xs from rfl,
      ih _ (fun y hy => away y (List.mem_cons_of_mem _ hy))]
    have same := LinuxUserProofs.Memory.byte_writeByte_of_location_ne sp back x.1 x.2 addr
      (fun c w r => away x List.mem_cons_self (sep _ _ _ w r))
    unfold LinuxUserProofs.Memory.byte LinuxUserProofs.Memory.location at same
    cases res : sp.resolve addr with
    | none => simp [AddressSpace.readByte?, res]
    | some loc =>
      rcases loc with ⟨m,p,o⟩
      simp only [res, Option.map_some] at same
      simp [AddressSpace.readByte?, res, same]

/-- A completed sequence of writes at distinct virtual addresses preserves
the watched PID-1 byte. The reached page-separation proof rules out aliases. -/
theorem gateByte_of_store_list {h s u xs addr} (m : Control.MachineControl h s)
    (active : Control.selected s)
    (store : u.external = {s.external with backing := Cleanup.applyByteStores (LinuxUserProofs.Memory.space s.external) s.external.backing xs})
    (away : ∀ x ∈ xs, x.1 ≠ addr) :
    Control.gateByte u addr = Control.gateByte s addr := by
  obtain ⟨ref,_,sid⟩ := m.user active
  have task : s.external.task? pid1 = some ref.task := Option.get_mem ref.present
  obtain ⟨_,_,_,sp,_,vm,_⟩ := m.images.source
  have chosen : LinuxUserProofs.Memory.space s.external = sp := by
    simp [LinuxUserProofs.Memory.space, KernelData.currentSpace?, KernelData.currentTask?, active.1, task, sid, vm]
  rw [chosen] at store
  unfold Control.gateByte
  rw [store]
  simp only [KernelData.task?] at task ⊢
  simp only [KernelData.space?] at vm ⊢
  simp only [task, bind, Option.bind, sid, vm,
    readByte_stores (m.separateBacking _ vm) xs s.external.backing addr away]

end ProvableZdr.Gate.Proof.CallSetup
