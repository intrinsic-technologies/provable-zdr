import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.Frame
import ProvableZdr.Gate.Proof.Machine.Pid1Slots

/-! # Boot ledger: generic frame facts for the marker-group call edges

* `fresh_step`: an edge with no `socket` call and no socket output keeps `Stage.fresh`
  (with no socket acquired, a `read` is never recorded as an echo).
* `raw_step`: an edge with no socket output keeps the session stream.
* `phase_step`: the monitor phase across an edge the observer ignores.
* `markerOnly_back`: a step that gives PID 1 no new descriptor keeps `MarkerOnly`. -/

namespace ProvableZdr.Gate.Proof.Boot
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Machine CallSetup

namespace K2a

/-- An edge with no `socket` (41) call and no socket output keeps `Stage.fresh`. -/
theorem fresh_step {h : List Edge} {e : Edge} (call : ∀ c, e.call = some c → c.nr ≠ 41)
    (out : e.events.filterMap installed.vsock.output = []) (old : Stage.fresh.Holds h) :
    Stage.fresh.Holds (h ++ [e]) := by
  obtain ⟨sock, chan, count⟩ := old
  refine ⟨?_, ?_, ?_⟩
  · rw [(privconst% ProvableZdr.Gate.Contracts.Wire.SocketRoute
      ProvableZdr.Gate.Contracts.Wire.SocketRoute.history_append), out, List.foldl_nil, sock]
    cases hc : e.call with
    | none => simp [io_acquire_eq, hc, Id.run, pure, Stage.sockets]
    | some c =>
      have nr := call c hc
      simp [io_acquire_eq, hc, nr, Id.run, pure, Stage.sockets]
  · simpa [vsockOut, history, out] using chan
  · have none : (e.call.any fun c => c.nr == 41 && c.result.any (· ≥ 0)) = false := by
      cases hc : e.call with
      | none => rfl
      | some c => simp [call c hc]
    simpa [List.filter_append, none] using count

/-- An edge with no socket output keeps the session stream. -/
theorem raw_step {h : List Edge} {e : Edge}
    (out : e.events.filterMap installed.vsock.output = []) :
    rawAt installed (h ++ [e]) = rawAt installed h := by
  have ops : vsockOut installed.vsock (history (h ++ [e])) = vsockOut installed.vsock (history h) := by
    simp [vsockOut, history, out]
  exact congrArg (fun xs => (channels xs).session) ops

/-- The monitor after one more edge. -/
theorem monAt_snoc (m : Model) (h : List Edge) (e : Edge) :
    monAt m (h ++ [e]) = {observe m (monAt m h) e with pos := (monAt m h).pos + 1} := by
  simp [monAt, monitor, history, List.foldl_append]

/-- The monitor phase across an edge whose observation keeps the phase. -/
theorem phase_step {h : List Edge} {e : Edge}
    (same : (observe installed (monAt installed h) e).session.phase =
      (monAt installed h).session.phase)
    (old : (monAt installed h).session.phase = .attest) :
    (monAt installed (h ++ [e])).session.phase = .attest := by
  rw [monAt_snoc]
  exact same.trans old

/-- A step that gives PID 1 no descriptor it did not have keeps `MarkerOnly`. -/
theorem markerOnly_back {s u : KernelState} (back : Pid1SlotsBack s.external u.external)
    (old : MarkerOnly s) : MarkerOnly u := by
  intro n f now
  obtain ⟨before, was, _, kept⟩ := back.held now
  have six := old n before was
  rcases kept with same | ⟨_, b, _, epoll⟩ | ⟨_, b, _, eventfd⟩ | ⟨_, b, _, timer⟩
  · exact same.trans six
  · rw [six] at epoll; cases epoll
  · rw [six] at eventfd; cases eventfd
  · rw [six] at timer; cases timer

end K2a
end ProvableZdr.Gate.Proof.Boot
