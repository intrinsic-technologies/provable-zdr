import LinuxUser.Syscalls.Memory.Mmap
import X86Proofs.Lift.Literal

namespace ProvableZdr.Gate.Proof.Boot
open LinuxUser Syscalls Memory

/-- The six words of the measured four-level paging probe at 0x400306. -/
def pagingProbe : Mmap.Arguments := ⟨2^47, 4096, 0, 0x100022, -1, 0⟩

/-- Every admitted mmap choice returns an errno and the identical kernel.
Even an allocation answer must use the out-of-range fixed address. -/
theorem paging_probe_errno (k : KernelData) (sid : AddressSpaceId) (space : AddressSpace)
    (choice : Mmap.Choice space k.placementFloor pagingProbe (Mmap.Form.ofAnonymous pagingProbe)) :
    ∃ err : Errno, Errno.restartCode? err.result = none ∧
      Mmap.effect k sid space pagingProbe choice = .returning err.result k := by
  cases choice with
  | allocated address =>
    obtain ⟨addr, candidate⟩ := address
    change addr = (2^47 : Nat) at candidate
    subst addr
    exact ⟨Errno.ENOMEM, rfl, by kernel_rfl⟩
  | failed err allowed =>
    have listed : [Errno.ENOMEM,Errno.EINVAL,Errno.EPERM,Errno.EACCES].contains err = true := by
      simpa only [Mmap.Form.mayFailWith, show (pagingProbe.offset.toNat % BackingStore.pageSize != 0) = false by rfl,
        Bool.or_false, show Mmap.Form.ofAnonymous pagingProbe = .anonymousPrivate by rfl,
        Mmap.Form.admitsRestart, Bool.true_and,
        Mmap.Form.failureErrnos?,Mmap.listedOrNotYet] using allowed
    refine ⟨err,?_,rfl⟩
    simp only [List.contains_iff_mem,List.mem_cons,List.not_mem_nil,or_false] at listed
    rcases listed with rfl | rfl | rfl | rfl <;> rfl
  | failedAfterUnmap _ replaces _ => contradiction

end ProvableZdr.Gate.Proof.Boot
