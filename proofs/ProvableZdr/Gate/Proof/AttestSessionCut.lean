import ProvableZdr.Gate.Proof.AttestIoctlEmission
import ProvableZdr.Gate.Proof.AttestMonitorPremises
import ProvableZdr.Gate.Contracts.Wire.AttestSessionPending
import ProvableZdr.Gate.Contracts.Wire.AttestReturnPC
import ProvableZdr.Gate.Proof.Machine.Pid1Phase
import ProvableZdr.Gate.Proof.ReplyCut
import ProvableZdr.Gate.Contracts.Receive.AttestDrawInterval

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser Contracts.Wire

local macro "feedSessions" : term => pure <| Lean.mkPrivateNameCore
  `ProvableZdr.Gate.Contracts.Receive.AttestDrawInterval `ProvableZdr.Gate.Proof.Receive.draw_feed |> Lean.mkIdent

/-- Request validation changes the monitor's validity bit. Only a device
response changes the reference session on a PID 1 ioctl. -/
theorem attest_ioctl_session {e c requests replies} (a : Monitor)
    (call : e.call = some c) (pid : c.tid = pid1) (nr : c.nr = 16)
    (output : e.events.filterMap installed.vsock.output = [])
    (seen : installed.nsm.observe e = (requests,replies)) (one : replies.length ≤ 1) :
    (observe installed a e).session = match replies with
      | [] => a.session
      | raw :: _ => step a.session (.nsm raw) := by
  have file (b : Monitor) (n : Int) :
      (privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.fileStep) b e c n = b := by
    rw [attest_file_step_eq]
    cases b.session.phase <;> simp [nr,Id.run,pure] <;> repeat' split <;> rfl
  have req (b : Monitor) (q : Attempt) (n : Int) :
      (privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.requestStep) b q e c n = b := by
    rw [attest_request_step_eq]; simp [nr]
  match replies, one with
  | [], _ | [_], _ =>
    cases requests <;> cases res : c.result <;> simp [observe,call,pid,nr,output,seen,res,Id.run,bind,pure,forIn,file,req]
    all_goals repeat' first | rw [file] | rw [req] | rw [feedSessions] | rfl | split

private theorem draw_session {e c} (a : Monitor) (call : e.call = some c) (pid : c.tid = pid1)
    (nr : c.nr = 318) (output : e.events.filterMap installed.vsock.output = [])
    (log : e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests) :
    (observe installed a e).session = match c.result with
      | none => a.session
      | some _ => step a.session (.draw ((returnedBytes e c c.args.arg1).getD .empty)) := by
  cases res : c.result <;> simp [observe,call,pid,nr,output,nsm_silent log,res,Id.run,bind,pure,forIn]
  all_goals repeat' first | rw [feedSessions] | rfl | split

/-- The ATTEST return phase alone supplies the buffer bound, including a
failed draw, a missing response, and a response whose request is being
checked separately for validity. -/
theorem attest_pending_of_phase {M : KernelState → Prop} (census : AttestSiteSteps M) (ph : AttestReturnPhase M)
    {h s w d u es c} (edge : AttestReturnEdge M h s w d u es c) : SendPendingCut installed (h ++ [⟨s,d,u,es⟩]) := by
  let e := Edge.mk s d u es
  let a := monAt installed h
  have parent := attest_actor edge.site c.tid (call_actor edge.call)
  have output : e.events.filterMap installed.vsock.output = [] := by simp [e,edge.empty]
  have phases := ph edge
  have small : a.session.pending.size < 8 := edge.inv.endpoint.memory.sendPending (by
    rcases phases with ⟨k,eq⟩ | ⟨nonce,n,eq⟩ <;> rw [eq] <;> intro reads <;> cases reads)
  have keepDraw (bs : ByteArray) : (step a.session (.draw bs)).pending.size < 8 := by
    rcases phases with ⟨key,eq⟩ | ⟨nonce,n,eq⟩ <;> change a.session.phase = _ at eq <;>
      generalize orig : a.session = state at eq small ⊢ <;> cases state with | mk l phase p actions =>
      cases eq
      first | exact small | exact draw_pending_small small
  have keepNsm (bs : ByteArray) : (step a.session (.nsm bs)).pending.size < 8 := by
    rcases phases with ⟨key,eq⟩ | ⟨nonce,n,eq⟩ <;> change a.session.phase = _ at eq <;>
      generalize orig : a.session = state at eq small ⊢ <;> cases state with | mk l phase p actions =>
      cases eq
      first | exact small | exact nsm_pending_small small
  intro _
  rw [monAt_snoc]
  change (observe installed a e).session.pending.size < 8
  rcases edge.number with ioctl | draw
  · cases obs : installed.nsm.observe e with
    | mk reqs replies =>
      have one := nsm_replies_le_one e
      rw [obs] at one
      rw [attest_ioctl_session a edge.call parent ioctl output obs one]
      cases replies <;> first | exact small | exact keepNsm _
  · have clean : u.external.drivers.nsmRequests = s.external.drivers.nsmRequests := by
      apply Classical.byContradiction; intro differs
      obtain ⟨c',observed,number⟩ := (census edge.inv edge.machine edge.network edge.turn edge.site edge.step).2.2 differs
      cases Option.some.inj (edge.call.symm.trans observed)
      omega
    rw [draw_session a edge.call parent draw output clean]
    cases c.result <;> first | exact small | exact keepDraw _

end ProvableZdr.Gate.Proof
