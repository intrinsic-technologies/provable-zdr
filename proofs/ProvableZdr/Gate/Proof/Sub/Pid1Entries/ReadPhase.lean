import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ReadEdgeCore
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.SiteCaller
import ProvableZdr.Gate.Proof.ReadOutcome
import ProvableZdr.Gate.Contracts.Reply.SessionPackets

/-! # The monitor's phase and the socket lifetime at a wire read (`ReadSitePhase`)

One part of `readHeaderBody.readCall`: at a PID-1 `read` in the read site the monitor is in a
receiving phase and the socket history is in its second lifetime.

* The phase comes from the read-section walk: the read was issued from the header loop or the
  body loop (`SiteReadCaller`), where the walk's pending facts (`PendingRead`) say that the
  monitor's session is the session of the last record point with more bytes pending, and the
  record at that point fixes a receiving phase.
* The lifetime comes from the trace alone, given that the session socket was connected by an
  emitted connect request (`SessionConnectEmitted`): a valid socket history accepts a connect
  to port 5000 only in its second lifetime, and a third `socket` call would invalidate it. -/

namespace ProvableZdr.Gate.Proof.Pid1Entries
open Spec Spec.Gate LinuxUser LinuxUserPrelude CallSetup
open Contracts.Wire Contracts.Reply

/-! ### Statements -/

/-! ### The socket lifetime -/

set_option quotPrecheck false
local notation "EmitOp" => privconst% ProvableZdr.Gate.Contracts.Wire.SocketRoute ProvableZdr.Gate.Contracts.Wire.SocketRoute.emit
local notation "Acquire" => privconst% ProvableZdr.Gate.Contracts.Wire.SocketRoute ProvableZdr.Gate.Contracts.Wire.SocketRoute.acquire
local notation "AppendOps" => privconst% ProvableZdr.Gate.Contracts.Wire.SocketRoute ProvableZdr.Gate.Contracts.Wire.SocketRoute.history_append

/-- An observed operation does not start a socket lifetime. -/
private theorem emit_creations (e : Edge) (s : SocketHistory) (op : SocketOp) :
    (EmitOp e s op).creations = s.creations := by
  cases op <;> simp only [socketOp_def, Id.run, pure]
  all_goals repeat' split
  all_goals rfl

private theorem emit_valid (e : Edge) (s : SocketHistory) (op : SocketOp)
    (ok : (EmitOp e s op).valid = true) : s.valid = true := by
  cases op <;> simp only [socketOp_def, Id.run, pure] at ok
  all_goals repeat' split at ok
  all_goals simp_all [Bool.and_eq_true]

private theorem fold_creations (e : Edge) (ops : List SocketOp) (s : SocketHistory) :
    (ops.foldl (EmitOp e) s).creations = s.creations := by
  induction ops generalizing s with
  | nil => rfl
  | cons op ops ih => rw [List.foldl_cons, ih, emit_creations]

private theorem fold_valid (e : Edge) (ops : List SocketOp) (s : SocketHistory)
    (ok : (ops.foldl (EmitOp e) s).valid = true) : s.valid = true := by
  induction ops generalizing s with
  | nil => exact ok
  | cons op ops ih => exact emit_valid e s op (ih _ ok)

/-- A valid socket history accepts a connect to port 5000 only in its second lifetime. -/
private theorem emit_session_connect (e : Edge) (s : SocketHistory) {id cid : Nat} {flag : Bool}
    (ok : (EmitOp e s (.connect id cid 5000 flag)).valid = true) : s.creations = 2 := by
  simp only [socketOp_def, Id.run, pure] at ok
  simp [Bool.and_eq_true] at ok
  exact ok.2.2

private theorem fold_session_connect (e : Edge) (ops : List SocketOp) (s : SocketHistory)
    {id cid : Nat} {flag : Bool} (mem : SocketOp.connect id cid 5000 flag ∈ ops)
    (ok : (ops.foldl (EmitOp e) s).valid = true) : s.creations = 2 := by
  induction ops generalizing s with
  | nil => cases mem
  | cons op ops ih =>
    rw [List.foldl_cons] at ok
    rcases List.mem_cons.mp mem with here | later
    · subst here
      exact emit_session_connect e s (fold_valid e ops _ ok)
    · rw [← emit_creations e s op]
      exact ih _ later ok

private theorem acquire_valid (m : Model) (s : SocketHistory) (e : Edge)
    (ok : (Acquire m s e).valid = true) : s.valid = true := by
  rw [socketAcquire_def] at ok
  dsimp only [Id.run, bind, pure] at ok
  repeat' split at ok
  all_goals simp_all [Bool.and_eq_true]

/-- In a valid socket history the second lifetime is the last: a further `socket` call is not
allowed. -/
private theorem acquire_second (m : Model) (s : SocketHistory) (e : Edge)
    (second : s.creations = 2) (ok : (Acquire m s e).valid = true) :
    (Acquire m s e).creations = 2 := by
  rw [socketAcquire_def] at ok ⊢
  dsimp only [Id.run, bind, pure] at ok ⊢
  repeat' split at ok
  all_goals simp_all

/-- A valid socket history that contains an observed connect to port 5000 is in its second
lifetime. -/
theorem second_of_connect (m : Model) (h : List Edge)
    (valid : (socketHistory m (history h)).valid = true)
    {e : Edge} {id cid : Nat} {flag : Bool} (mem : e ∈ h)
    (event : SocketOp.connect id cid 5000 flag ∈ e.events.filterMap m.vsock.output) :
    (socketHistory m (history h)).creations = 2 := by
  suffices all : ∀ xs : List Edge, (socketHistory m (history xs.reverse)).valid = true →
      e ∈ xs.reverse → (socketHistory m (history xs.reverse)).creations = 2 by
    simpa using all h.reverse (by simpa using valid) (by simpa using mem)
  intro xs
  induction xs with
  | nil => intro _ mem; simp at mem
  | cons x xs ih =>
    rw [List.reverse_cons]
    intro ok mem
    rw [AppendOps] at ok ⊢
    have acquired := fold_valid x _ _ ok
    rw [fold_creations]
    rcases List.mem_append.mp mem with earlier | here
    · exact acquire_second m _ x (ih (acquire_valid m _ x acquired) earlier) acquired
    · obtain rfl := List.mem_singleton.mp here
      exact fold_session_connect e _ _ event ok

/-! ### The monitor's phase -/

/-- The monitor is receiving at a wire read. -/
theorem read_receiving (pending : PendingRead) (caller : SiteReadCaller) {h s w d u es c}
    (inv : Invariant installed h s w) (site : siteAt h s = .readFrame)
    (call : (Edge.mk s d u es).call = some c) (pid : c.tid = pid1) (nr : c.nr = 0) :
    Receiving (monAt installed h).session.phase := by
  obtain ⟨task, entry, found, carries, number⟩ := carried_of_call call pid
  have zero : (Engine.syscallNumber entry.context).toNat = 0 := number.symm.trans nr
  obtain ⟨header, body⟩ := pending inv found carries
  have receiving : ∀ {h0 s0 w0} {A : ByteArray}, Trail h0 s0 w0 h s → Buffered h0 h A →
      Receiving (monAt installed h).session.phase := by
    intro h0 s0 w0 A trail buffered
    have stored := trail.since.record
    rw [buffered.1]
    generalize (monAt installed h0).session.phase = ph at stored
    cases ph <;> first | constructor | exact False.elim stored
  rcases caller inv site found carries zero with issued | issued
  · obtain ⟨h0, s0, w0, trail, A, buffered, _⟩ := header issued
    exact receiving trail buffered
  · obtain ⟨h0, s0, w0, trail, t, n, copied, buffered, _⟩ := body issued
    exact receiving trail buffered

/-! ### The phase at a wire read -/

end ProvableZdr.Gate.Proof.Pid1Entries
