import ProvableZdr.Gate.Proof.CrossTask
import ProvableZdr.Gate.Proof.ReplyCatalogCases
namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser

/-- Each of the three call-policy branches is covered by the shared reply census. -/
theorem replyNumber_of_permitted {e c} (allowed : permittedCall installed e c) :
    c.nr ∈ gateReplyNumbers := by
  have member := allowed.1
  split at member
  · exact (by decide : ([0,1,2,3,9,16,34,41,42,57,61,62,228,230,293,318] : List Nat) ⊆ gateReplyNumbers) member
  · split at member
    · exact (by decide : Llama2c.allowedNumbers ⊆ gateReplyNumbers) member
    · exact (by decide : ([1,33,34,59,117,119,231,302] : List Nat) ⊆ gateReplyNumbers) member

end ProvableZdr.Gate.Proof
