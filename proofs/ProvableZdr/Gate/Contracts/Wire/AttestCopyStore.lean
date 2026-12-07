import ProvableZdr.Gate.Contracts.CallSetup.FallthroughHistory
import ProvableZdr.Gate.Contracts.CallSetup.SlotStores

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof Proof.CallSetup LinuxUser LinuxUserProofs LinuxUserPrelude LinuxUser.Loader

private theorem byte_after_suffix (sp : AddressSpace) (sep : CryptoBridge.SeparateBacking sp)
    (xs : List (Nat × UInt8)) (back : BackingStore) (addr : Nat)
    (apart : ∀ x ∈ xs, x.1 ≠ addr) :
    LinuxUserProofs.Memory.byte sp (Cleanup.applyByteStores sp back xs) addr = LinuxUserProofs.Memory.byte sp back addr := by
  induction xs generalizing back with
  | nil => rfl
  | cons x xs ih =>
    change LinuxUserProofs.Memory.byte sp (Cleanup.applyByteStores sp (LinuxUserProofs.Memory.writeByte sp back x.1 x.2) xs) addr = _
    rw [ih _ (fun y mem => apart y (List.mem_cons_of_mem _ mem))]
    exact LinuxUserProofs.Memory.byte_writeByte_of_location_ne sp back x.1 x.2 addr
      (fun _ w r => apart x List.mem_cons_self (sep _ _ _ w r))

/-- Read back a byte actually written by the selected instruction, even
when its store list also contains earlier writes and later disjoint writes. -/
theorem encoder_store_byte {h s u i addr value earlier suffix}
    (machine : Control.MachineControl h s) (active : Control.selected s)
    (store : u.external = {s.external with backing := Cleanup.applyByteStores (LinuxUserProofs.Memory.space s.external) s.external.backing (pid1Stores s i)})
    (writes : pid1Stores s i = earlier ++ (addr,value) :: suffix)
    (apart : ∀ x ∈ suffix, x.1 ≠ addr)
    (lo : 0x408000 ≤ addr) (hi : addr < 0x408000 + 0x14c728) :
    Control.gateByte u addr = some value := by
  obtain ⟨ref,_,sid⟩ := machine.user active
  have task : s.external.task? pid1 = some ref.task := Option.get_mem ref.present
  let bss : LoadSegment := ⟨6,0,0x408000,0,0x14c728,4096⟩
  have member : bss ∈ Qemu.image.loads := List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  have off : addr - 0x408000 < bss.memsz := by change _ < 0x14c728; omega
  obtain ⟨sp,m,p,vm,mapped,back,perms,_,_⟩ := machine.images.segment member off
  have eq : bss.vaddr + (addr - 0x408000) = addr := by change 0x408000 + _ = _; omega
  rw [eq] at mapped
  have chosen : LinuxUserProofs.Memory.space s.external = sp := by
    simp [LinuxUserProofs.Memory.space, KernelData.currentSpace?,KernelData.currentTask?,active.1,task,sid,vm]
  have located := LinuxUserProofs.Memory.location_of_mapping sp addr m p mapped back
  have inside : addr % BackingStore.pageSize < BackingStore.pageSize := Nat.mod_lt _ (by decide)
  have user : AddressSpace.isUserAddress addr = true := by
    change decide (addr < 2^47 - 4096) = true
    exact decide_eq_true (by omega)
  rw [chosen,writes] at store
  let prior := Cleanup.applyByteStores sp s.external.backing earlier
  have read := byte_after_suffix sp (machine.separateBacking _ vm) suffix (LinuxUserProofs.Memory.writeByte sp prior addr value) addr apart
  simp only [LinuxUserProofs.Memory.byte, LinuxUserProofs.Memory.writeByte,located,LinuxUserProofs.Memory.read_write _ _ _ _ _ _ inside inside] at read
  unfold Control.gateByte
  rw [store]
  let k := s.external
  change ((k.task? pid1).bind fun t => (k.space? t.space).bind fun sp' =>
    if AddressSpace.isUserAddress addr then sp'.readByte?
      (Cleanup.applyByteStores sp k.backing (earlier ++ (addr,value) :: suffix)) .read addr else none) = some value
  change k.task? pid1 = some ref.task at task
  change k.space? _ = some sp at vm
  simp only [task,Option.bind_some,sid,vm,user,ite_true]
  simp [task,sid,vm,user,AddressSpace.readByte?,AddressSpace.resolve,mapped,back,perms,bss,
    LoadSegment.permissions,AddressSpace.Permissions.allows,PF_R,PF_W,PF_X,
    Cleanup.applyByteStores,List.foldl_append,prior,LinuxUserProofs.Memory.writeByte,located] at read ⊢
  exact read

end ProvableZdr.Gate.Contracts.Wire
