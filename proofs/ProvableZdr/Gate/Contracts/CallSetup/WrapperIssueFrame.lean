import ProvableZdr.Gate.Contracts.CallSetup.WrapperIssuePrefix

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.Bridge X86.UserProcess

/-- The remaining memory and context condition for *concurrent* invocations.
It applies only to peers on the exact prelude in this archived history. -/
def ConcurrentWrapperPeers (p : SyscallPrelude) (h : List Edge) : Prop :=
  ∀ {pre s i u body}, h = pre ++ (⟨s,.run i,u,[]⟩ : Edge) :: body →
    Control.selected s → Ordinary pid1 s i u →
    gateCallLength s.RIP.toNat = some 5 → relativeBranchAt s.RIP.toNat = some p.entry →
    body.filterMap parentInstruction = p.sites → (∀ e ∈ body, ∃ pc, parentAt e.before pc) →
    outstandingChild pre ≠ none → ∀ e ∈ body, WrapperPeer ⟨⟨s,.run i,u,[]⟩,5⟩ e

end ProvableZdr.Gate.Proof.CallSetup
