import ProvableZdr.Gate.Proof.Pid1Prov.SavedSource

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUser.Syscalls.Memory Census.Prov
open CallSetup Contracts.Reply

private theorem mmapSite {pc nr : Nat} (row : (pc,nr) ∈ Coverage.syscallRows) (num : nr = 9) :
    pc = 0x400306 :=
  (show ∀ p ∈ Coverage.syscallRows, p.2 = 9 → p.1 = 0x400306 by decide +kernel) _ row num

/-- The source archive locates the saved issue of this pending mmap. The
wrapper's literal columns therefore suffice at any later reply. -/
theorem mmapArguments_at_reply {h s w} (inv : Invariant installed h s w) (mi : MachineInv s)
    (past : PriorTransfers h) (machines : ∀ e ∈ h, MachineInv e.before)
    (call : KernelData.PendingSyscall s.external pid1) (nr : Engine.syscallNumber call.entry.context = 9) :
    Mmap.Arguments.decode (Engine.syscallArguments call.entry.context) =
      ⟨0x800000000000,0x1000,0,0x100022,0xffffffffffffffff,0⟩ := by
  obtain ⟨_,found,phase⟩ := pendingSyscall_lookup call
  obtain ⟨pc,_,ret,row,_⟩ :=
    Coverage.pid1SiteNumbers_of_ctx mi.pid1Ctx _ _ found phase 9 (by rw [nr]; rfl)
  have ip : (savedIssueContext call.entry).RIP.toNat = 0x400306 := by
    change (call.entry.returnPoint.rip - 2).toNat = _
    rw [ret]
    change (pc+2-2).toNat = _
    rw [BitVec.add_sub_cancel]
    exact mmapSite row rfl
  have facts := savedTable_of_parent inv past machines
    (entry := call.entry) ⟨_,found,Or.inl phase⟩ (ip ▸ by decide)
  have args : Engine.syscallArguments (savedIssueContext call.entry) = Engine.syscallArguments call.entry.context := rfl
  exact args ▸ mmapArguments_of_table facts ip

end ProvableZdr.Gate.Proof.Pid1Prov
