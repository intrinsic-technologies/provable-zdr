import ProvableZdr.Gate.Contracts.Wire.AttestPhase
import ProvableZdr.Gate.Contracts.Wire.AttestEvents

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser

local macro "sessionFeed" : term => pure <| Lean.mkIdent
  (Lean.mkPrivateNameCore `ProvableZdr.Spec.Gate.Observation `ProvableZdr.Spec.Gate.feed)
local macro "unfoldFeed" : tactic => do
  let name := Lean.mkIdent (Lean.mkPrivateNameCore `ProvableZdr.Spec.Gate.Observation `ProvableZdr.Spec.Gate.feed)
  `(tactic| unfold $name:ident)
local macro "unfoldModify" : tactic => do
  let name := Lean.mkIdent (Lean.mkPrivateNameCore `ProvableZdr.Spec.Gate.Observation `ProvableZdr.Spec.Gate.modifyAttempt)
  `(tactic| unfold $name:ident)

private theorem feed_session (a : Monitor) (i : Input) :
    (sessionFeed a i).session = step a.session i := by
  unfoldFeed
  simp only [Id.run, bind, pure]
  repeat' first | rfl | split | unfoldModify

private theorem accepted_session (a : Monitor) (bs : ByteArray) :
    (acceptBytes a bs).session = a.session := by
  unfold acceptBytes
  simp only [Id.run, pure, bind]
  repeat' first | rfl | split | unfoldModify

/-- For a completed send on the session socket, a short pending input prefix
keeps the observer in the frame's continuation phase. -/
theorem observed_full_send_phase {m : Model} {a : Monitor} {e : Edge} {c file id bs socket next} {f : Frame}
    (call : e.call = some c) (parent : c.tid = pid1) (write : c.nr = 1)
    (returned : c.result = some (Int.ofNat f.encode.size))
    (fd : e.callFile c = some file) (target : file.target = .socket socket)
    (sid : m.vsock.socketId file = some id) (peer : m.vsock.peer e.before file = some (3,5000))
    (events : e.events.filterMap m.vsock.output = [.stream id bs]) (nsm : m.nsm.observe e = ([],[]))
    (live : a.terminalKill = false)
    (sending : a.session.phase = .sending f next)
    (short : a.session.pending.size < 8) (running : next ≠ .paused) :
    (observe m a e).session.phase = next := by
  have phase := full_send_phase sending short running
  have acceptedSending : (acceptBytes a bs).session.phase = .sending f next := by
    simpa only [accepted_session] using sending
  simp [observe, call, parent, write, returned, fd, target, sid, peer, events, nsm, live,
    acceptedSending, Id.run, bind, pure, forIn]
  rw [feed_session]
  simpa only [accepted_session] using phase

/-- Every returning socket write either reaches its continuation or starts
truncation, including a short send and the terminal continuation. -/
theorem observed_send_outcome {m : Model} {a : Monitor} {e : Edge} {c file id bs socket next ret} {f : Frame}
    (call : e.call = some c) (parent : c.tid = pid1) (write : c.nr = 1)
    (returned : c.result = some ret)
    (fd : e.callFile c = some file) (target : file.target = .socket socket)
    (sid : m.vsock.socketId file = some id) (peer : m.vsock.peer e.before file = some (3,5000))
    (events : e.events.filterMap m.vsock.output = [.stream id bs]) (nsm : m.nsm.observe e = ([],[]))
    (live : a.terminalKill = false)
    (sending : a.session.phase = .sending f next)
    (short : a.session.pending.size < 8)  :
    (observe m a e).session.phase = next ∨ (observe m a e).session.phase = .truncating := by
  let complete := ret == Int.ofNat f.encode.size
  have phase : (step a.session (.sent complete)).phase = next ∨
      (step a.session (.sent complete)).phase = .truncating := by
    by_cases h : complete = true ∧ next ≠ .paused
    · exact .inl (h.1 ▸ full_send_phase sending short h.2)
    · apply Or.inr
      apply terminal_send_phase _ sending
      cases eq : complete <;> simp_all
  have acceptedSending : (acceptBytes a bs).session.phase = .sending f next := by
    simpa only [accepted_session] using sending
  simp [observe, call, parent, write, returned, fd, target, sid, peer, events, nsm, live,
    acceptedSending, Id.run, bind, pure, forIn]
  simpa only [feed_session,accepted_session,complete,Int.ofNat_eq_natCast] using phase

/-- A positive returning send preserves the parser's buffer bound even when
the write is short and the reference session enters truncation. -/
theorem observed_return_pending {m : Model} {a : Monitor} {e : Edge} {c file id bs socket next ret} {f : Frame}
    (call : e.call = some c) (parent : c.tid = pid1) (write : c.nr = 1)
    (returned : c.result = some ret)
    (fd : e.callFile c = some file) (target : file.target = .socket socket)
    (sid : m.vsock.socketId file = some id) (peer : m.vsock.peer e.before file = some (3,5000))
    (events : e.events.filterMap m.vsock.output = [.stream id bs]) (nsm : m.nsm.observe e = ([],[]))
    (live : a.terminalKill = false)
    (sending : a.session.phase = .sending f next)
    (short : a.session.pending.size < 8) :
    (observe m a e).session.pending.size < 8 := by
  have size := send_pending_short (ret == Int.ofNat f.encode.size) sending short
  have acceptedSending : (acceptBytes a bs).session.phase = .sending f next := by
    simpa only [accepted_session] using sending
  simp [observe, call, parent, write, returned, fd, target, sid, peer, events, nsm, live,
    acceptedSending, Id.run, bind, pure, forIn]
  simpa only [feed_session,accepted_session,Int.ofNat_eq_natCast] using size

end ProvableZdr.Gate.Contracts.Wire
