import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.ModelOpen
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Paths

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

theorem parent_open_arguments {s : KernelState} {h} (mi : MachineInv s)
    (table : Sub.Pid1Stack.Pid1Table h s) (call : KernelData.PendingSyscall s.external pid1)
    (number : (Engine.syscallNumber call.entry.context).toNat = 2) :
    ((Engine.syscallArguments call.entry.context).arg1.toNat,(Engine.syscallArguments call.entry.context).arg2.toNat)
      ∈ Sub.Pid1OpenSites.openSites := by
  have nr : Engine.syscallNumber call.entry.context = 2 := BitVec.eq_of_toNat_eq number
  obtain ⟨_,found,phase⟩ := pendingSyscall_lookup call
  obtain ⟨pc,_,ret,measured,_⟩ := Coverage.pid1SiteNumbers_of_ctx mi.pid1Ctx _ _ found phase 2 number
  have rows : ∀ p ∈ Coverage.syscallRows, p.2 = 2 → (Census.Prov.gateTable p.1).isSome := by decide +kernel
  have known : (Census.Prov.gateTable (Pid1Prov.savedIssueContext call.entry).RIP.toNat).isSome := by
    change (Census.Prov.gateTable (call.entry.returnPoint.rip - 2).toNat).isSome
    rw [ret]
    change (Census.Prov.gateTable (pc + 2 - 2).toNat).isSome
    rw [BitVec.add_sub_cancel]
    exact rows (pc.toNat,2) measured rfl
  exact Sub.Pid1OpenSites.openArguments_of_table mi call nr
    ((table.2 _ found).2 _ (.inl phase) known)

/-- The four PID-1 wrappers have known pointers and flags. The first two preserve the
tree. The other two name the model path, whose allocator and existing inode are both 7. -/
theorem openFileSystem : ForNumber 2 FileSystemAway := by
  intro h s w tid answers r call inv mi sites pending number ran
  have nr : Engine.syscallNumber call.entry.context = 2 := BitVec.eq_of_toNat_eq number
  rw [nr] at ran
  by_cases pid : tid = pid1
  · subst tid
    have args := parent_open_arguments mi sites.pid1Table call number
    simp only [Sub.Pid1OpenSites.openSites, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at args
    rcases args with ⟨_,flags⟩ | ⟨_,flags⟩ | ⟨ptr,flags⟩ | ⟨ptr,flags⟩
    · exact open_unchanged_flags (.inl (BitVec.eq_of_toNat_eq flags)) ran
    · exact open_unchanged_flags (.inr (.inl (BitVec.eq_of_toNat_eq flags))) ran
    · exact model_open_fileSystem inv sites.modelCursor call (BitVec.eq_of_toNat_eq ptr)
        (.inl (BitVec.eq_of_toNat_eq flags)) ran
    · exact model_open_fileSystem inv sites.modelCursor call (BitVec.eq_of_toNat_eq ptr)
        (.inr (BitVec.eq_of_toNat_eq flags)) ran
  · exact child_open_fileSystem mi pid call nr ran

end ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames
