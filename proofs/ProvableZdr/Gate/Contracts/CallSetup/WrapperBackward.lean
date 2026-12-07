import ProvableZdr.Gate.Contracts.CallSetup.WrapperRows
import ProvableZdr.Gate.Contracts.CallSetup.VisibleHistory
import ProvableZdr.Gate.Contracts.CallSetup.IncomingTransfers

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser

private def preludePath (p : SyscallPrelude) : InstructionPath :=
  ⟨fun n => p.sites[n]?.getD p.issue,p.sites.length⟩

def measuredPreludes : List SyscallPrelude :=
  [getrandomPrelude,readPrelude,writePrelude,wait4Prelude,killPrelude,forkSyscallPrelude]

set_option maxRecDepth 8192 in
private theorem measured_paths (p : SyscallPrelude) (member : p ∈ measuredPreludes) :
    ProtectedInterior (preludePath p) ∧
    (∀ j : Fin (preludePath p).steps, ((preludePath p).pc (j.val+1)).toNat ∉ ReleasePC.repeatString) ∧
    (∀ j : Fin (preludePath p).steps, (preludePath p).pc (j.val+1) ≠ 0x400000) ∧
    (preludePath p).pc (preludePath p).steps = p.issue ∧
    (List.range (preludePath p).steps).map (preludePath p).pc = p.sites := by
  unfold ProtectedInterior
  simp only [measuredPreludes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

/-- Invert a reached wrapper SYSCALL to its entire actual instruction prelude.
All six wrappers include their first instruction. The retained source contexts
let a consumer check task/child provenance across intervening decisions. -/
theorem wrapper_issue_history (p : SyscallPrelude) (member : p ∈ measuredPreludes)
    (coverage : GateTransferCoverage) {h t w} (inv : Invariant installed h t w) (atIssue : parentAt t p.issue) :
    ∃ pre body, h = pre ++ body ∧ body.filterMap parentInstruction = p.sites ∧
      ∀ e ∈ body, ∃ pc, parentAt e.before pc := by
  obtain ⟨protectedPath,single,away,finish,pcs⟩ := measured_paths p member
  obtain ⟨pre,body,eq,trace,seen⟩ := NoExceptionalIncoming.visible_history
    (p := preludePath p) (NoExceptionalIncoming.of_transfers protectedPath single coverage) inv
    (fun j hj => away ⟨j,hj⟩) (Nat.le_refl _) (finish ▸ atIssue)
  exact ⟨pre,body,eq,trace.trans pcs,seen⟩

end ProvableZdr.Gate.Proof.CallSetup
