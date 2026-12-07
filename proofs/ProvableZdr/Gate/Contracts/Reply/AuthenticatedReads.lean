import ProvableZdr.Gate.Contracts.Reply.EdgeCut
import ProvableZdr.Gate.Proof.Certificates
import ProvableZdr.Gate.Proof.Receive
import ProvableZdr.Gate.Contracts.Reply.PacketSource
import ProvableZdr.Gate.Contracts.Wire.ObservedRead
import ProvableZdr.Gate.Contracts.CallSetup.Joint
import ProvableZdr.Gate.Contracts.Attempt.Private
import ProvableZdr.Gate.Proof.FaithfulFacts

namespace ProvableZdr.Gate.Contracts.Reply
open Spec Spec.Gate Proof LinuxUser

set_option quotPrecheck false

theorem request_index_bound {k i start fs p} (path : RequestPath k i start fs p) : i < 2^64 := by
  induction path with
  | accept _ _ opened =>
    by_cases bound : i < 2^64
    · exact bound
    · simp [openReq,bound,guard,failure,Alternative.failure,bind,Option.bind] at opened
  | skip _ _ _ _ ih | advance _ _ _ _ _ ih => exact ih

end ProvableZdr.Gate.Contracts.Reply
