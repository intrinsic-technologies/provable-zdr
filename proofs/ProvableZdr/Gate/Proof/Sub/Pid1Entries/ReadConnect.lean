import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ReadPhase

/-! # The socket lifetime at a wire read, from the record point (`ReadSitePhase`)

The second half of `ReadSitePhase`, by the record route: every wire read of the read site lies on a trail
that starts at a selected record-point visit (`Trail`), and at a record point the trace already
holds an observed connect to port 5000 (`ConnectedAtRecord`). A valid
socket history that contains that connect is in its second lifetime (`second_of_connect`). -/

namespace ProvableZdr.Gate.Proof.Pid1Entries
open Spec Spec.Gate LinuxUser LinuxUserPrelude CallSetup
open Contracts.Wire Contracts.Reply

/-- At a selected record point the trace holds an observed connect to port 5000. Supplier:
`ReadParts.sessionConnected_at_record`, whose conclusion `Extra.SessionConnected h` unfolds to
this one. -/
def ConnectedAtRecord : Prop :=
  ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP = 0x400b5d →
    ∃ e ∈ h, ∃ id cid flag,
      SocketOp.connect id cid 5000 flag ∈ e.events.filterMap installed.vsock.output

/-- On a trail of the read section the socket history is in its second lifetime. -/
theorem trail_second (connected : ConnectedAtRecord) {h0 s0 w0 h s w}
    (inv : Invariant installed h s w) (trail : Trail h0 s0 w0 h s) :
    (socketHistory installed (history h)).creations = 2 := by
  obtain ⟨e, mem, id, cid, flag, event⟩ :=
    connected trail.since.inv0 trail.since.sel0 trail.since.pc0
  obtain ⟨rest, eq, _⟩ := trail.since.tail
  exact second_of_connect installed h inv.endpoint.channels.sockets
    (by rw [eq]; exact List.mem_append_left _ mem) event

/-- A wire read of the read site lies on a trail. -/
theorem read_trail (pending : PendingRead) (caller : SiteReadCaller) {h s w d u es c}
    (inv : Invariant installed h s w) (site : siteAt h s = .readFrame)
    (call : (Edge.mk s d u es).call = some c) (pid : c.tid = pid1) (nr : c.nr = 0) :
    ∃ h0 s0 w0, Trail h0 s0 w0 h s := by
  obtain ⟨task, entry, found, carries, number⟩ := carried_of_call call pid
  have zero : (Engine.syscallNumber entry.context).toNat = 0 := number.symm.trans nr
  obtain ⟨header, body⟩ := pending inv found carries
  rcases caller inv site found carries zero with issued | issued
  · obtain ⟨h0, s0, w0, trail, _⟩ := header issued
    exact ⟨h0, s0, w0, trail⟩
  · obtain ⟨h0, s0, w0, trail, _⟩ := body issued
    exact ⟨h0, s0, w0, trail⟩

/-- `ReadSitePhase` from the walk's pending-read facts, the caller of a saved read entry and the
connect in the trace at the record point. -/
theorem readSitePhase_of_record (pending : PendingRead) (caller : SiteReadCaller)
    (connected : ConnectedAtRecord) : ReadSitePhase := by
  intro h s w d u es c inv _ site _ call pid nr
  obtain ⟨h0, s0, w0, trail⟩ := read_trail pending caller inv site call pid nr
  exact ⟨read_receiving pending caller inv site call pid nr, trail_second connected inv trail⟩

end ProvableZdr.Gate.Proof.Pid1Entries
