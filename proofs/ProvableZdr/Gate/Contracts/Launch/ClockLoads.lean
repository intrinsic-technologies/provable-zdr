import LinuxUserProofs.Lift.Eval
import ProvableZdr.Gate.Proof.Invariant

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUser.Loader LinuxUserPrelude LinuxUserProofs X86 X86Proofs

/-- The BSS pages of PID 1 give the lift's data-read permission even if a
conditional branch has changed the processor state. -/
private theorem bss_readable_of_task {h s} (images : Control.ImageLayout h s)
    (current : s.external.current = some pid1) (t : Task) (found : s.external.task? pid1 = some t)
    (a : BitVec 64) (n : Nat) (lo : 0x408000 ≤ a.toNat) (hi : a.toNat + n ≤ 0x408000 + 0x14c728) :
    Readable s.external a n := by
  let bss : LoadSegment := ⟨6, 0, 0x408000, 0, 0x14c728, 4096⟩
  have member : bss ∈ Qemu.image.loads := List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  refine ⟨by change a.toNat + n ≤ 2^47; omega, ?_⟩
  intro j lt
  have bound : a.toNat + j - 0x408000 < bss.memsz := by change _ < 0x14c728; omega
  obtain ⟨space, m, bp, vm, page, backing, perm, _⟩ := images.segment member bound
  have active : LinuxUserProofs.Memory.space s.external = space := by
    simp [LinuxUserProofs.Memory.space, KernelData.currentSpace?, KernelData.currentTask?, current, found, images.taskSpace t found, vm]
  have addr : bss.vaddr + (a.toNat + j - 0x408000) = a.toNat + j := by change 0x408000 + _ = _; omega
  refine ⟨m, by simpa only [active, addr] using page, ?_⟩
  change m.pagePermissions.allows .read = true
  cases kind : m.kind <;> cases state : m.fileState <;>
    simp [AddressSpace.Mapping.pagePermissions, backing, kind, state, perm, bss, AddressSpace.Permissions.allows,
      LoadSegment.permissions, PF_R, PF_W, PF_X]

/-- The BSS pages of PID 1 give the lift's data-read permission even if a
conditional branch has changed the processor state. -/
theorem bss_readable {h s w} (inv : Invariant installed h s w) (current : s.external.current = some pid1)
    (a : BitVec 64) (n : Nat) (lo : 0x408000 ≤ a.toNat) (hi : a.toNat + n ≤ 0x408000 + 0x14c728) :
    Readable s.external a n := by
  obtain ⟨t, found, _⟩ := inv.endpoint.pid1Process.task
  exact bss_readable_of_task inv.endpoint.refined.machine.images current t found a n lo hi

end ProvableZdr.Gate.Proof
