import ProvableZdr.Gate.Proof.CallActor
import ProvableZdr.Gate.Proof.SiteCase
import ProvableZdr.Gate.Contracts.Wire.AttestReturnPC
import ProvableZdr.Gate.Proof.Machine.Pid1Phase

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude Contracts.Wire

/-! # Where NSM replies are observed

`nsm_reply_shape`: an edge on which the NSM model observes a reply submits
a request and is PID 1's reply to an NSM ioctl. `nsm_reply_site`: from an
invariant state, such an accepted step is at the ATTEST site, given the
per-site gate obligations (`MachineGateCase`, whose `GatePost` carries the
clause that NSM requests occur only at ATTEST). -/

theorem nsm_reply_shape {e : Edge} (reply : (installed.nsm.observe e).2 ≠ []) :
    (installed.nsm.observe e).1 ≠ [] ∧ (∃ answers, e.decision = .reply answers) ∧
      ∃ c, e.call = some c ∧ c.tid = pid1 ∧ c.nr = 16 := by
  revert reply
  simp only [installed,nsmAPI,Option.get_some,ne_eq]
  generalize (e.after.external.drivers.nsmRequests.extract e.before.external.drivers.nsmRequests.size
    e.after.external.drivers.nsmRequests.size).toList.map octets = reqs
  intro reply
  cases reqs with
  | nil => simp [guard,failure,Alternative.failure] at reply
  | cons r rs =>
    refine ⟨by simp,?_⟩
    cases d : e.decision with
    | reply answers =>
      refine ⟨⟨answers,rfl⟩,?_⟩
      cases call : e.call with
      | none => simp [d,call,guard,failure,Alternative.failure] at reply
      | some c =>
        by_cases ok : c.tid = pid1 ∧ c.nr = 16
        · exact ⟨c,rfl,ok.1,ok.2⟩
        · exfalso
          apply reply
          simp [d,call,guard,failure,Alternative.failure]
          intro t n
          exact absurd ⟨t,n⟩ ok
    | _ => simp [d,guard,failure,Alternative.failure] at reply

/-- `nsm_ioctl_return_cut` at one edge whose source satisfies the machine invariant. -/
theorem nsm_ioctl_return_at {h w} {e : Edge} (inv : Invariant installed h e.before w)
    (mi : MachineInv e.before) (accepted : Engine.step P e.before e.decision = .next e.after e.events)
    (isReply : ∃ answers, e.decision = .reply answers)
    (isIoctl : ∃ c, e.call = some c ∧ c.tid = pid1 ∧ c.nr = 16) (active : gateUser e.after) :
    e.after.RIP = 0x4000f8 := by
  obtain ⟨s,d,u,es⟩ := e
  obtain ⟨a,rfl⟩ := isReply
  obtain ⟨c,call,pid,number⟩ := isIoctl
  have pc := attest_reply_return_pc mi (Pid1Phase.reply inv mi accepted) call pid (.inl number) active
  simpa only [number,if_true] using pc

/-- `nsm_reply_enter_none` at one edge whose source satisfies the machine invariant: no
reached-state premise. -/
theorem nsm_reply_enter_none_at {h w} {e : Edge} (inv : Invariant installed h e.before w)
    (mi : MachineInv e.before) (step : Engine.step P e.before e.decision = .next e.after e.events)
    (reply : (installed.nsm.observe e).2 ≠ []) : enterSite e.after = none := by
  obtain ⟨_,isReply,isIoctl⟩ := nsm_reply_shape reply
  by_cases live : gateUser e.after
  · have rip := nsm_ioctl_return_at inv mi step isReply isIoctl live
    unfold enterSite
    split
    · rfl
    · rw [rip]
      simp only [show (0x4000f8 : BitVec 64).toNat = 0x4000f8 from rfl]
      have notFail : (0x4000f8 : Nat) ∉ ReleasePC.failHeaders := by decide
      simp [notFail]
  · unfold enterSite
    have off : (e.after.external.current != some pid1 ||
        !(e.after.external.task? pid1).any (fun t => t.phase.isUser)) = true := by
      unfold gateUser at live
      cases c : (e.after.external.current != some pid1) <;>
        cases a : (e.after.external.task? pid1).any (fun t => t.phase.isUser) <;> simp_all
    rw [if_pos off]

end ProvableZdr.Gate.Proof
