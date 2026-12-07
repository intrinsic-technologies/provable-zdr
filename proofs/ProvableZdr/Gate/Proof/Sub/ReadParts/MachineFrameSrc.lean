import ProvableZdr.Gate.Proof.Sub.ReadParts.MachineBssSrc
import ProvableZdr.Gate.Proof.Sub.ReadParts.ReadFrameAt

/-! # The kernel relation of PID 1's read at the read site, at one source

`readSite_krel` (`MachineFrame.lean`) at one source with its `SourceFacts`, outside
`Machine.HistoryInduction`: the saved receive is `readWaitOrigin_src` and the buffer placement
`readSite_buffer_bss_on`. `readSite_nsm_src` is the `nsm` input of `readEdgeAt_of`
(`ReadReplyFrame.nsm`). -/

namespace ProvableZdr.Gate.Proof.ReadParts
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs
open LinuxUser.Syscalls LinuxUser.Syscalls.Files
open Contracts.Wire Receive

/-- `readSite_krel` at one source with its `SourceFacts`. -/
theorem readSite_krel_src {h s w d u es c} (rsp : RspOn h)
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (site : siteAt h s = .readFrame) (step : Engine.step P s d = .next u es)
    (call : (Edge.mk s d u es).call = some c) (pid : c.tid = pid1) (nr : c.nr = 0) :
    KRel c.args.arg2.toNat c.args.arg3.toNat s.external u.external ∧ es = [] ∧
    ∀ (ch : SessionFd) task entry wait, ch.call installed ⟨s,d,u,es⟩ c → u.external.task? pid1 = some task →
      task.phase = .blocked entry wait →
      Engine.syscallArguments entry.context = c.args ∧ wait.references.head? = some ch.ofd := by
  obtain ⟨pos, bss, _⟩ := readSite_buffer_bss_on rsp inv site call pid nr
  apply readSite_krel_at inv src.machine site step call pid nr pos bss
  intro task entry wait found phase zero
  obtain ⟨file, flags, shape, _, _⟩ := readWaitOrigin_src inv src site found phase zero
  exact ⟨file, flags, shape⟩

/-- PID 1's read at the read site keeps the NSM requests (`ReadReplyFrame.nsm`), at one source. -/
theorem readSite_nsm_src {h s w d u es c} (rsp : RspOn h)
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (site : siteAt h s = .readFrame) (step : Engine.step P s d = .next u es)
    (call : (Edge.mk s d u es).call = some c) (pid : c.tid = pid1) (nr : c.nr = 0) :
    u.external.drivers.nsmRequests = s.external.drivers.nsmRequests :=
  (readSite_krel_src rsp inv src site step call pid nr).1.bss.nsmRequests

end ProvableZdr.Gate.Proof.ReadParts
