import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentFrameReserve
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.FrameFresh
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.SessionRoute
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.FrameRawQuiet
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentRepWindow
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentDocWindow
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentReadyWindow
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentFailWindow

/-! # The wire cut at the five frame CALLs

`frame_of_evidence` assembles the wire cut at a frame CALL from three inputs:
* `channel`: `session_route` gives the descriptor, `ch.live` and the route.
* `fresh`: no byte of a frame is outstanding when PID 1 arrives at a frame CALL. `frame_fresh`
  (`FrameFresh.lean`) splits the history after the last send reset (`FrameIdle.last_where`): the reset leaves the count
  zero (`FrameIdle.observe_reset`, `FrameIdle.zero_entry`) and the stream on a record boundary
  (`FrameTrack.frame_boundary`), and the edges after it carry no counted or session byte
  (`frame_raw_quiet`).
* `authorized`: the reservation and the continuation record for the frame the session sends,
  one clause per CALL (DOC, READY, REP, and the two FAIL writes): `doc_authorized`
  (`ParentDocWindow.lean`), `ready_authorized` (`ParentReadyWindow.lean`), `rep_authorized`
  (`ParentRepWindow.lean`) and `fail_authorized` (`ParentFailWindow.lean`). -/

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- The five frame CALLs, by their compiled position. -/
theorem frame_authorized {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (hist : h ≠ []) (sel : Control.selected s) (run : Engine.step P s (.run i) = .next u es)
    (quiet : NoEmission h s (.run i) u es) (cut : CutArrival h s (.run i) u es w)
    (on : Control.selected u) (target : u.RIP.toNat ∈ ReleasePC.frameWrites) :
    ∀ f next, (monAt installed h).session.phase = .sending f next →
      ∃ b j, Reserve (rxAt installed h) w.ready w.next f b j ∧ SendRecord u (rxAt installed h) f next w := by
  intro f next phase
  have cases : ∀ n ∈ ReleasePC.frameWrites, n = ReleasePC.documentWrite ∨ n = ReleasePC.readyWrite ∨
      n = ReleasePC.replyWrite ∨ n ∈ ReleasePC.failWrites := by decide
  rcases cases _ target with pc | pc | pc | pc
  · exact doc_authorized inv src hist sel run quiet cut on pc phase
  · exact ready_authorized inv src hist sel run quiet cut on pc phase
  · exact rep_authorized inv src hist sel run quiet cut on pc phase
  · exact fail_authorized inv src hist sel run quiet cut on pc phase

/-- A selected arrival at a frame CALL preserves the wire refinement. -/
theorem frame_call {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (hist : h ≠ []) (sel : Control.selected s) (run : Engine.step P s (.run i) = .next u es)
    (quiet : NoEmission h s (.run i) u es) (cut : CutArrival h s (.run i) u es w)
    (on : Control.selected u) (target : u.RIP.toNat ∈ ReleasePC.frameWrites) :
    WireRefinement installed (h ++ [⟨s,.run i,u,es⟩]) u w := by
  exact frame_of_evidence inv src hist sel run quiet cut on target
    (session_route inv src sel run on target)
    (frame_fresh inv src hist sel run quiet cut on target)
    (frame_authorized inv src hist sel run quiet cut on target)

end ProvableZdr.Gate.Proof.QuietRest.ParentWire
