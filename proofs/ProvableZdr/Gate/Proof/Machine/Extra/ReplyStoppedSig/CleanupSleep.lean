import ProvableZdr.Gate.Proof.Sub.KfSigkill.ConfigFdIssueFixed

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup Census Census.Prov Sub.Kept
open KfSigkill KfSigkill.ConfigFd.Issue

private def cleanupLive : List Span :=
  [⟨0x4008eb,0x40090e,[]⟩,⟨0x400920,0x400970,[]⟩,
   ⟨0x4003d0,0x4003e8,[0x400900]⟩,⟨0x400330,0x40034b,[0x400951]⟩]

private theorem cleanupRbx {h s w} (inv : Invariant installed h s w) (src : CryptoParts h s)
    (sel : Control.selected s) (ip : s.RIP.toNat = 0x40094b) : s.regValue .rbx = 0x44dfb8 := by
  apply (privconst% ProvableZdr.Gate.Proof.Sub.KfSigkill.ConfigFdIssueFixed
    ProvableZdr.Gate.Proof.KfSigkill.ConfigFd.Issue.assigned) (anchor := 0x4008e6)
    (live := cleanupLive) inv src sel ip (by decide +kernel)
    ⟨⟨0x400920,0x400970,[]⟩, by decide, rfl, by decide⟩
  intro h t v i u es prior before active atPC run
  have written := (F4005f0.row4008e6.step prior.endpoint.refined.machine active (BitVec.toNat_inj.mp atPC) run).1.writes
  change u.regValue .rbx = t.regValue .rsp + 8 at written
  rw [written,fixedRsp before.current active atPC (value := 0x44dfb0) (by decide +kernel)]
  rfl

/-- The cleanup caller supplies the request at RSP+8 and the EINTR remainder at RSP+24. -/
theorem cleanupSleepBuffers {h s w} (inv : Invariant installed h s w) (src : CryptoParts h s)
    (sel : Control.selected s) (ip : s.RIP.toNat = 0x400951) :
    s.regValue .rsi = 0x44dfb8 ∧ s.regValue .r14 = 0x44dfc8 := by
  refine ⟨?_,sleepRemainder inv src sel ip⟩
  apply (privconst% ProvableZdr.Gate.Proof.Sub.KfSigkill.ConfigFdIssueFixed
    ProvableZdr.Gate.Proof.KfSigkill.ConfigFd.Issue.assigned) (anchor := 0x40094b)
    (live := [⟨0x40094e,0x400951,[]⟩]) inv src sel ip (by decide +kernel)
    ⟨_,List.mem_cons_self,rfl,by decide⟩
  intro h t v i u es prior before active atPC run
  have written := (F4005f0.row40094b.step prior.endpoint.refined.machine active (BitVec.toNat_inj.mp atPC) run).1.writes
  exact (show u.regValue .rsi = t.regValue .rbx from written).trans (cleanupRbx prior before active atPC)

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
