import LinuxUserProofs.VM.WriteFile
import LinuxUserProofs.VM.UserMemory
import ProvableZdr.Gate.Proof.Files.WeightsResultHistory
import ProvableZdr.Gate.Proof.Files.CreateRun
import ProvableZdr.Gate.Proof.Files.CreateSchedule
import ProvableZdr.Gate.Proof.Files.WeightsBirth
import ProvableZdr.Gate.Proof.Files.WeightsWriteTasks

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Files

/-- Every subrange of the release's RW BSS can be read by a PID-1 syscall,
including a zero-length read at its upper endpoint. -/
theorem weights_bss_readable {h s w} (inv : Invariant installed h s w)
    (active : s.external.current = some pid1) (addr : BitVec 64) (count : Nat)
    (lower : 0x408000 ≤ addr.toNat) (upper : addr.toNat + count ≤ 0x554728) :
    ∀ n ≤ count, ∃ sp, s.external.currentSpace? = some sp ∧
      sp.accessiblePrefix s.external.backing .read addr.toNat n = n := by
  let seg : Loader.LoadSegment := ⟨6,0,0x408000,0,0x14c728,4096⟩
  have member : seg ∈ Qemu.image.loads := List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  have layout := inv.endpoint.refined.machine.images
  obtain ⟨_,_,_,sp,_,vm,_⟩ := layout.source
  obtain ⟨t,found,_⟩ := inv.endpoint.pid1Process.task
  have selected : s.external.currentSpace? = some sp := by
    simp [KernelData.currentSpace?,KernelData.currentTask?,active,found,layout.taskSpace t found,vm]
  have current : LinuxUserProofs.Memory.space s.external = sp := by simp [LinuxUserProofs.Memory.space,selected]
  intro n upto
  refine ⟨sp,selected,?_⟩
  rw [←current]
  apply VM.accessiblePrefix_of_accessible s.external addr n .Memory_Read (.inl rfl)
  · intro i before
    let off := addr.toNat + i - 0x408000
    have inside : off < seg.memsz := by change addr.toNat + i - 0x408000 < 0x14c728; omega
    obtain ⟨here,m,p,atSpace,atByte,back,perms,_,_⟩ := layout.segment member inside
    cases Option.some.inj (vm.symm.trans atSpace)
    have absolute : seg.vaddr + off = addr.toNat + i := by change 0x408000 + (addr.toNat + i - 0x408000) = _; omega
    rw [absolute] at atByte
    refine ⟨m,current ▸ atByte,?_⟩
    have writable : m.permissions.write = true := by rw [perms]; dsimp [seg]; decide
    have anon := inv.endpoint.refined.machine.privateWrites.anonymous _ atSpace _ m atByte writable
    simp [AddressSpace.Mapping.pagePermissions,back,anon,perms,seg,AddressSpace.Permissions.allows,
      Machine.Platform.access,Loader.LoadSegment.permissions] <;> decide
  · change addr.toNat + n ≤ 2^47
    omega
  · intro a p offset located
    rw [current] at located
    exact (inv.endpoint.refined.machine.backingPages _ vm).allocated _ _ (VM.location_backing_page located)

theorem weights_bss_access_ok {h s w} (inv : Invariant installed h s w)
    (active : s.external.current = some pid1) (addr : BitVec 64) (count : Nat)
    (lower : 0x408000 ≤ addr.toNat) (upper : addr.toNat + count ≤ 0x554728) :
    ∀ n ≤ count, VM.AccessOk s.external .read addr.toNat n := by
  intro n upto
  obtain ⟨sp,selected,full⟩ := weights_bss_readable inv active addr count lower upper n upto
  exact VM.AccessOk.of_full selected full

end ProvableZdr.Gate.Proof.Files
