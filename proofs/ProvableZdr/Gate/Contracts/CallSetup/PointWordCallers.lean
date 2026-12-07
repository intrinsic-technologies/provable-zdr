import ProvableZdr.Gate.Contracts.CallSetup.PointImmediates
import ProvableZdr.Gate.Contracts.CallSetup.PeerSource
import ProvableZdr.Gate.Contracts.Receive.LoadPublic
import ProvableZdr.Gate.Contracts.Receive.LoadAgreement
import ProvableZdr.Gate.Contracts.Receive.LoadPeer
import ProvableZdr.Gate.Contracts.CallSetup.ForwardSites
import ProvableZdr.Gate.Contracts.CallSetup.SetupLabeledExpand

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser Crypto

theorem sec1_callers_of_tag (coverage : GateTransferCoverage) (session : Receive.LoadSession)
    (tag : ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP = 0x401efb →
      s.RFLAGS.DF = 0 ∧ Control.gateByte s 0x4510c0 = some 4) : Sec1Callers := by
  intro h s w inv sel pc
  have decode : s.RIP.toNat = PointSite.decode.pc := congrArg BitVec.toNat pc
  obtain ⟨df,seen⟩ := tag inv sel pc
  refine ⟨point_prefix_at_call .decode coverage inv sel decode,
    ⟨df,PointWord.at_call (.heap .decode) coverage inv sel decode,?_⟩,seen⟩
  intro i
  obtain rfl : i = ⟨0,by decide⟩ := Fin.ext (by have lim : i.val < 1 := i.isLt; change i.val = 0; omega)
  exact ⟨(Receive.load_peer_pointers session coverage inv sel pc).2,PointWord.at_call .decodeLength coverage inv sel decode⟩

/-- `sec1_callers_of_tag` at one history, from its transfers and its LOAD session. -/
theorem sec1_callers_at_of_tag_on {h} (transfers : PriorTransfers h) (session : Receive.LoadSessionIn h)
    (tag : ∀ {s w}, Invariant installed h s w → Control.selected s → s.RIP = 0x401efb →
      s.RFLAGS.DF = 0 ∧ Control.gateByte s 0x4510c0 = some 4) : Sec1CallersAt h := by
  intro s w inv sel pc
  have decode : s.RIP.toNat = PointSite.decode.pc := congrArg BitVec.toNat pc
  obtain ⟨df,seen⟩ := tag inv sel pc
  refine ⟨point_prefix_at_call_on .decode transfers inv sel decode,
    ⟨df,PointWord.at_call_on (.heap .decode) transfers inv sel decode,?_⟩,seen⟩
  intro i
  obtain rfl : i = ⟨0,by decide⟩ := Fin.ext (by have lim : i.val < 1 := i.isLt; change i.val = 0; omega)
  exact ⟨(Receive.load_peer_pointers_on session transfers inv sel pc).2,
    PointWord.at_call_on .decodeLength transfers inv sel decode⟩

end ProvableZdr.Gate.Proof.CallSetup
