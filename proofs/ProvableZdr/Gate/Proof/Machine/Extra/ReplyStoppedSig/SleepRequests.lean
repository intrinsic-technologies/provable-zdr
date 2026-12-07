import ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedSig.CleanupSleep
import ProvableZdr.Gate.Census.Rows.F400980P2
import ProvableZdr.Gate.Census.Rows.F4011a0P09

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup Census Census.Prov Sub.Kept
open KfSigkill KfSigkill.ConfigFd.Issue

private def releaseLive : List Span := [⟨0x400f4c,0x400f56,[]⟩,⟨0x400330,0x40034b,[0x400f56]⟩,⟨0x400f5b,0x400f5f,[]⟩]

private theorem releaseBase {h s w} (inv : Invariant installed h s w) (src : CryptoParts h s)
    (sel : Control.selected s) (ip : s.RIP.toNat = 0x400f51) : s.regValue .r15 = 0x44bfb0 := by
  apply (privconst% ProvableZdr.Gate.Proof.Sub.KfSigkill.ConfigFdIssueFixed
    ProvableZdr.Gate.Proof.KfSigkill.ConfigFd.Issue.assigned) (anchor := 0x400f47)
    (live := releaseLive) inv src sel ip (by decide +kernel)
    ⟨⟨0x400f4c,0x400f56,[]⟩, by decide, rfl, by decide⟩
  intro h t v i u es prior before active atPC run
  have written := (F400980P2.row400f47.step prior.endpoint.refined.machine active (BitVec.toNat_inj.mp atPC) run).1.writes
  change u.regValue .r15 = t.regValue .rsp + 0x10 at written
  rw [written,fixedRsp before.current active atPC (value := 0x44bfa0) (by decide +kernel)]
  rfl


private theorem releaseArg {h s w} (inv : Invariant installed h s w) (src : CryptoParts h s)
    (sel : Control.selected s) (ip : s.RIP.toNat = 0x400f56) :
    s.regValue .rsi = 0x44bfb0 := by
  apply (privconst% ProvableZdr.Gate.Proof.Sub.KfSigkill.ConfigFdIssueFixed
    ProvableZdr.Gate.Proof.KfSigkill.ConfigFd.Issue.assigned) (anchor := 0x400f51)
    (live := [⟨0x400f54,0x400f56,[]⟩]) inv src sel ip (by decide +kernel)
    ⟨_,List.mem_cons_self,rfl,by decide⟩
  intro h t v i u es prior before active atPC run
  have written := (F400980P2.row400f51.step prior.endpoint.refined.machine active (BitVec.toNat_inj.mp atPC) run).1.writes
  exact (show u.regValue .rsi = t.regValue .r15 from written).trans (releaseBase prior before active atPC)

private def launchLive : List Span := [⟨0x40383f,0x403852,[]⟩,⟨0x400330,0x40034b,[0x403849]⟩]

private theorem launchBase {h s w} (inv : Invariant installed h s w) (src : CryptoParts h s)
    (sel : Control.selected s) (ip : s.RIP.toNat = 0x403844) : s.regValue .rbp = 0x447b30 := by
  apply (privconst% ProvableZdr.Gate.Proof.Sub.KfSigkill.ConfigFdIssueFixed
    ProvableZdr.Gate.Proof.KfSigkill.ConfigFd.Issue.assigned) (anchor := 0x403837)
    (live := launchLive) inv src sel ip (by decide +kernel)
    ⟨⟨0x40383f,0x403852,[]⟩, by decide, rfl, by decide⟩
  intro h t v i u es prior before active atPC run
  have written := (F4011a0P09.row403837.step prior.endpoint.refined.machine active (BitVec.toNat_inj.mp atPC) run).1.writes
  change u.regValue .rbp = t.regValue .rsp + 0x160 at written
  rw [written,fixedRsp before.current active atPC (value := 0x4479d0) (by decide +kernel)]
  rfl


private theorem launchArg {h s w} (inv : Invariant installed h s w) (src : CryptoParts h s)
    (sel : Control.selected s) (ip : s.RIP.toNat = 0x403849) :
    s.regValue .rsi = 0x447b30 := by
  apply (privconst% ProvableZdr.Gate.Proof.Sub.KfSigkill.ConfigFdIssueFixed
    ProvableZdr.Gate.Proof.KfSigkill.ConfigFd.Issue.assigned) (anchor := 0x403844)
    (live := [⟨0x403847,0x403849,[]⟩]) inv src sel ip (by decide +kernel)
    ⟨_,List.mem_cons_self,rfl,by decide⟩
  intro h t v i u es prior before active atPC run
  have written := (F4011a0P09.row403844.step prior.endpoint.refined.machine active (BitVec.toNat_inj.mp atPC) run).1.writes
  exact (show u.regValue .rsi = t.regValue .rbp from written).trans (launchBase prior before active atPC)

/-- Every measured sleep request is in the gate's BSS. The wrapper copies the original RSI into RDX. -/
theorem nanosleepRequestAtIssue {h s w} (inv : Invariant installed h s w) (src : CryptoParts h s)
    (on : Control.selected s) (pc : s.RIP = 0x400349) :
    s.regValue .rdx = 0x44dfb8 ∨ s.regValue .rdx = 0x44bfb0 ∨ s.regValue .rdx = 0x447b30 := by
  let b := (0x400349,Wrappers.pre400349)
  obtain ⟨start,⟨f,head,_,site,_,kept⟩,values⟩ :=
    callerAtIssue (b := b) (by decide +kernel) (by decide) inv src.transfers (CryptoHistory.machines src) on (by rw [pc]; rfl)
  obtain ⟨_,_,prior,before,sel⟩ := caller inv src head
  have moved : s.regValue .rdx = f.edge.before.regValue .rsi :=
    (values .rdx).trans (kept .rsi (by decide))
  rw [moved]
  rw [show gateDirectSources (wrapperEntryPC b).toNat = [0x400951,0x400f56,0x403849] by decide +kernel] at site
  simp only [List.mem_cons,List.not_mem_nil,or_false] at site
  rcases site with a | a | a
  · exact .inl (cleanupSleepBuffers prior before sel a).1
  · exact .inr (.inl (releaseArg prior before sel a))
  · exact .inr (.inr (launchArg prior before sel a))

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
