import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.ReplyFrame
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.ReplyObservation
import ProvableZdr.Gate.Proof.Sub.SealSite.AttestRequestSite
import ProvableZdr.Gate.Contracts.Wire.AttestResponseMonitor

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc
open Spec Spec.Gate LinuxUser Contracts.Wire

/-- The submitted request and reply update the monitor on the completion edge itself. -/
theorem sendsDoc_at_reply {pre : List Edge} {e : Edge} {v c raw}
    (edge : AttestReturnEdge MachineInv pre e.before v e.decision e.after e.events c)
    (ioctl : c.nr = 16) (observed : (installed.nsm.observe e).2 = [raw]) {doc}
    (decoded : document raw = some doc) : SendsDoc (pre ++ [e]) doc := by
  obtain ⟨key,request,phase,expected,log⟩ := Pid1Crypto.attest_ioctl_expected_of_origin
    Pid1Crypto.attestRetryOrigin_proof Pid1Crypto.attestIoctlNsm_proof edge ioctl
  have seen : installed.nsm.observe e = ([request],[raw]) := Prod.ext log observed
  have pid := attest_actor edge.site c.tid (call_actor edge.call)
  have output : e.events.filterMap installed.vsock.output = [] := by rw [edge.empty]; rfl
  refine ⟨.load key, ?_⟩
  rw [Sub.SealSite.monAt_snoc_session, attest_submission_with_response edge.call pid ioctl output seen phase expected]
  simpa only [decoded] using attest_response_phase phase raw

/-- The response observation identifies the ATTEST site and makes this an emitting edge. -/
private theorem attestEdge {h s w answers u es args raw} (inv : Invariant installed h s w)
    (mi : MachineInv s) (step : Engine.step P s (.reply answers) = .next u es)
    (call : (Edge.mk s (.reply answers) u es).call = some ⟨pid1,16,args,some 0⟩)
    (seen : (installed.nsm.observe ⟨s,.reply answers,u,es⟩).2 = [raw]) (empty : es = []) :
    AttestReturnEdge MachineInv h s w (.reply answers) u es ⟨pid1,16,args,some 0⟩ := by
  have site := Sub.SealSite.attestRequestSite inv step (by rw [seen]; simp)
  have act : actor s (.reply answers) = some pid1 := call_actor call
  refine ⟨inv,mi,rfl,by simp [engineTurn,act],by simp [gateSite,act,site],step,?_,call,.inl rfl,empty⟩
  unfold Emitting
  rw [step]
  intro quiet
  have absent := congrArg Prod.snd quiet.2.1
  rw [seen] at absent
  contradiction

/-- The bytes observed by the monitor have the driver's natural-number size bound
at the zero-result wrapper RET. -/
theorem ioctlReplyAtBounded {h s w} (inv : Invariant installed h s w)
    (selected : Control.selected s) (pc : s.RIP.toNat = 0x4000f8)
    (chain : (0x402efc :: ch) <+: Sub.Kept.callSites h) (zero : s.regValue .rax = 0) :
    ∃ pre post raw, h = pre ++ post ∧ (∀ y ∈ post, Sub.SealSite.QuietEdge y) ∧
      (∀ doc, document raw = some doc → SendsDoc pre doc) ∧
      raw.size ≤ 12288 ∧ wordAt s 0x447a68 raw.size ∧ bytesAt s 0x44e040 raw := by
  have src := inv.sourceFacts
  obtain ⟨pre,e,tail,v,c,ret⟩ := replyArrival inv src selected pc chain zero
  rcases e with ⟨before,d,after_,es⟩
  obtain ⟨answers,dec⟩ := ret.reply
  change d = .reply answers at dec
  subst d
  obtain ⟨tid,n,args,result⟩ := c
  have pid : tid = pid1 := ret.pid
  have nr : n = 16 := ret.ioctl
  have res : result = some 0 := ret.zero
  subst tid; subst n; subst result
  obtain ⟨raw,size,seen,count,bytes,empty⟩ := replyObservation ret.prior ret.source.machine ret.step ret.call
  have edge := attestEdge ret.prior ret.source.machine ret.step ret.call seen empty
  exact ⟨pre ++ [⟨before,.reply answers,after_,es⟩],tail,raw,by simp [ret.split],ret.quiet,
    fun _ decoded => sendsDoc_at_reply edge rfl seen decoded,size,ret.frame inv src raw size count bytes⟩

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc
