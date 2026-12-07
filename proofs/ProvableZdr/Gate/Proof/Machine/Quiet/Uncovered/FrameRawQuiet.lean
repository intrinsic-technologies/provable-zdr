import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.FrameIdle
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.SessionRoute
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.FrameRelease

/-! # The session wire from the last send reset to a frame CALL

At a frame CALL the monitor sends. `frame_fresh` (`ParentFrameEvidence.lean`) splits the history
`h = g ++ post` after the last edge that completes a session write (`FrameIdle.Completes`) or enters
the send. On `post` the monitor sends throughout and no edge completes a session write. The claim
gives the two wire facts `frame_fresh` reads on `post`:
* the session stream is unchanged;
* every stream the monitor counts (peer `(3,5000)`) carries no byte.

The boundary of the session stream at `g` is `FrameTrack.frame_boundary`. The proof is
`FrameRelease.raw_quiet`: a session write completes before PID 1 runs again. -/

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- After the last send reset before a frame CALL, the session stream is unchanged and no stream
the monitor counts carries a byte. -/
theorem frame_raw_quiet {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (run : Engine.step P s (.run i) = .next u es)
    (on : Control.selected u) (target : u.RIP.toNat ∈ ReleasePC.frameWrites)
    {g post} (split : h = g ++ post)
    (sending : ∀ a b, post = a ++ b → FrameIdle.Sends (monAt installed (g ++ a)).session.phase)
    (noSent : ∀ y ∈ post, ¬ FrameIdle.Completes installed y) :
    rawAt installed h = rawAt installed g ∧
    ∀ y ∈ post, ∀ id bs, SocketOp.stream id bs ∈ y.events.filterMap installed.vsock.output →
      FrameIdle.peerOf installed y = some (3,5000) → bs = .empty :=
  FrameRelease.raw_quiet inv src sel run on target split sending noSent

end ProvableZdr.Gate.Proof.QuietRest.ParentWire
