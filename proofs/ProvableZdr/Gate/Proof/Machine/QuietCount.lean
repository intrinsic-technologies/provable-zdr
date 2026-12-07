import ProvableZdr.Gate.Contracts.Reply.SessionPackets
import ProvableZdr.Gate.Proof.SiteCase

/-! # Socket count across a quiet edge

A successful `socket` (41) is the only increment of `socketHistory.creations`, and a quiet edge
keeps the socket history (`NoEmission`), so it adds no successful `socket` call and keeps
`ChannelFacts.count`. -/

namespace ProvableZdr.Gate.Proof.QuietCount
open Spec Spec.Gate LinuxUser

set_option quotPrecheck false
local notation "AppendOps" => privconst% ProvableZdr.Gate.Contracts.Wire.SocketRoute ProvableZdr.Gate.Contracts.Wire.SocketRoute.history_append

/-- A silent edge that keeps the socket history makes no successful `socket` call. -/
theorem not_socket {m : Model} {h : List Edge} {e : Edge}
    (output : e.events.filterMap m.vsock.output = [])
    (same : socketHistory m (history (h ++ [e])) = socketHistory m (history h)) :
    (e.call.any fun c => c.nr == 41 && c.result.any (· ≥ 0)) = false := by
  rw [AppendOps, output, List.foldl_nil] at same
  have creations := congrArg SocketHistory.creations same
  cases ec : e.call with
  | none => rfl
  | some c =>
    cases rc : c.result with
    | none => simp [rc]
    | some n =>
      by_cases nr : c.nr = 41
      · by_cases pos : n ≥ 0
        · exfalso
          simp [Contracts.Reply.socketAcquire_def, ec, nr, rc, pos, Id.run, pure] at creations
        · simp [rc, pos]
      · simp [nr]

/-- The socket count of the channel facts across a quiet edge. -/
theorem count {h : List Edge} {s d u es}
    (old : (h.filter fun x => x.call.any fun c => c.nr == 41 && c.result.any (· ≥ 0)).length ≤ 2)
    (quiet : NoEmission h s d u es) :
    ((h ++ [Edge.mk s d u es]).filter fun x =>
      x.call.any fun c => c.nr == 41 && c.result.any (· ≥ 0)).length ≤ 2 := by
  have none := not_socket (m := installed) (h := h) quiet.1 quiet.2.2.2.1
  simp only [List.filter_append, List.length_append, List.filter_cons, none, List.filter_nil]
  simpa using old

end ProvableZdr.Gate.Proof.QuietCount
