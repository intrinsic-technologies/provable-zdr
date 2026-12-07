import ProvableZdr.Gate.Contracts.Receive.AttestDrawJoin
import ProvableZdr.Gate.Contracts.CallSetup.WrapperSolo

namespace ProvableZdr.Gate.Proof.Receive
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.Bridge X86 X86Proofs X86.UserProcess CallSetup CryptoBridge

/-- The recognized wrapper prelude supplies the saved entry itself, including
its number and return RIP. A selected user task cannot already be pending. -/
theorem attest_issue_installs_draw {h issue w} (inv : Invariant installed h issue.before w)
    (origin : WrapperIssuePrefix getrandomPrelude h issue)
    (step : Engine.step P issue.before issue.decision = .next issue.after issue.events) :
    InstallsDrawEntry issue := by
  cases origin with
  | @push pre s i u body c j split src live call direct target _ _ first child choice active ip =>
    obtain ⟨row,_,atRow,_⟩ := gateCallSite_of_length direct
    have listed := relative_source_listed (atRow ▸ row.control.1) (atRow ▸ row.control.2.1) (by decide) (by decide) target
    have caller : s.RIP = 0x401453 := BitVec.toNat_inj.mp (List.mem_singleton.mp (wrapper_issue_callers.2.1 ▸ listed))
    have stack := src.endpoint.refined.machine.dispatcher.stack _ (Control.activeContext live.1 live.2)
      (.inl (by change 0x4011b1 ≤ s.RIP.toNat ∧ s.RIP.toNat ≤ 0x4057e4; rw [caller]; decide))
    have rsp : s.regValue .rsp = 0x4479d0 := BitVec.toNat_inj.mp stack
    have slot : pushAddr s = 0x4479c8 := by change s.regValue .rsp - 8 = _; rw [rsp]; rfl
    have free : outstandingChild pre = none := by
      cases child : outstandingChild pre with
      | none => rfl
      | some tid =>
        have window := src.endpoint.refined.lifetime.parent tid child live.1 live.2
        rw [caller] at window
        exact ((by decide : ¬ChildWindow 0x401453) window).elim
    obtain ⟨task,entry,_,found,phase,_,number,ret,_⟩ := call_to_syscall_context getrandomPrelude
      (split ▸ inv) live call direct target (by rw [slot]; decide) (by rw [slot]; decide) first
      (child free) active ip (choice ▸ step)
    refine ⟨entry,number,ret,?_,task,found,phase⟩
    rintro ⟨other,early,old⟩
    have user := active.2
    simp [early,old,Task.Phase.isUser] at user

end ProvableZdr.Gate.Proof.Receive
