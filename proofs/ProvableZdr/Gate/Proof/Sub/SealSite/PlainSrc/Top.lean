import ProvableZdr.Gate.Proof.Sub.SealSite.PlainSrc.PlainChildJoin
import ProvableZdr.Gate.Proof.Sub.SealSite.CallReturnsSrc
import ProvableZdr.Gate.Proof.Sub.SealSite.KillPhaseSrc
import ProvableZdr.Gate.Proof.Sub.PostForkRows.LaunchReadSrc
import ProvableZdr.Gate.Proof.Sub.PostForkRows.SilentAt
import ProvableZdr.Gate.Proof.Sub.SealSite.SendKeptSrc

/-! # The reply plaintext on the source facts

`SendKeptSrc.PlaintextAt` from the `InvSrc` mirror of the `Plain*` chain
(`Plain.Src.replyPlaintext_of_suppliers`, `PlainSrc/PlainChildJoin.lean`) and the source-local
launch suppliers:

| premise of the mirror | supplier |
|---|---|
| `CallReturns` | `Plain.callReturnsAt` (`CallReturnsSrc`) |
| `KillPhase` | `killPhaseAt_holds` (`KillPhaseSrc`) |
| `ReadPipeAt` | `PostForkRows.launchReadPipe_src` (`LaunchReadSrc`) |
| `PostForkSilent` | `PostForkRows.postForkSilent_at` (`SilentAt`) |

Every supplier takes `Invariant` and `SourceFacts`; the mirror's premises take the bundle
`InvSrc`, so each is the supplier applied to the bundle's two parts.

`Sub.SealSite.plaintextAt` (the premise of `frame_window_src` that `SendKeptSrc` pinned) is stated
here rather than in `SendKeptSrc`, since the mirror imports `SendKeptSrc` for `PlaintextAt`. -/

namespace ProvableZdr.Gate.Proof.Sub.SealSite.Plain.Src
open Spec Spec.Gate LinuxUser

theorem callReturns_src : CallReturns :=
  fun g run found carries shown => Plain.callReturnsAt g.toInvariant g.src run found carries shown

theorem killPhase_src : KillPhase :=
  fun g sel pc => killPhaseAt_holds g.toInvariant g.src sel pc

theorem readPipe_src {marked : Bool} : ReadPipeAt marked :=
  fun g saved _ _ => PostForkRows.launchReadPipe_src g.toInvariant g.src saved

theorem postForkSilent_src : PostForkSilent :=
  fun g => PostForkRows.postForkSilent_at g.toInvariant g.src

/-- The reply plaintext on the mirror's bundle, from post-fork silence. -/
theorem replyPlaintext_of_post (post : PostForkSilent) : ReplyPlaintext :=
  replyPlaintext_of_suppliers callReturns_src killPhase_src post readPipe_src

/-- `SendKeptSrc.PlaintextAt` from post-fork silence. -/
theorem plaintextAt_of_post (post : PostForkSilent) : SealSite.PlaintextAt :=
  fun inv src sel pc => replyPlaintext_of_post post ⟨inv, src⟩ sel pc

end ProvableZdr.Gate.Proof.Sub.SealSite.Plain.Src

namespace ProvableZdr.Gate.Proof.Sub.SealSite

/-- The reply plaintext at a state with source facts: the plaintext the session seals at the reply
AES call `0x40659f` is the bytes at `0x5510f1`. -/
theorem plaintextAt : PlaintextAt :=
  Plain.Src.plaintextAt_of_post Plain.Src.postForkSilent_src

end ProvableZdr.Gate.Proof.Sub.SealSite
