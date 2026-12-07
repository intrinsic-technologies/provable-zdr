import ProvableZdr.Gate.Proof.Sub.Kept.BodyLength
import ProvableZdr.Gate.Contracts.CallSetup.Joint

/-! # The step after a row's anchor

Helpers for a `Never` row. `BodyLength.lean` has the general ones (`rip_of_on`, `not_on_of_all`,
`after_edge`, `after_anchor_on`); `anchor_after_edge` is `after_edge` under the name the E2 and
ReplyReturnOrigin files use. `ChildArm.lean` keeps private copies. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86Proofs CallSetup Census Census.Prov

namespace Sub.Kept

/-- The edge after a split of a reached history: its step, and the next edge starts where it
ended (or the history ends there). -/
theorem anchor_after_edge {h0 rest : List Edge} {e0 : Edge} {s : KernelState}
    (reach : Reached installed (h0 ++ e0 :: rest) s) :
    Engine.step P e0.before e0.decision = .next e0.after e0.events ∧
    ((rest = [] ∧ s = e0.after) ∨ ∃ x post, rest = x :: post ∧ x.before = e0.after) :=
  after_edge reach

end Sub.Kept
end ProvableZdr.Gate.Proof
