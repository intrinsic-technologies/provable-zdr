import ProvableZdr.Gate.Proof.Sub.Port.BootEmission.Marker

namespace ProvableZdr.Gate.Proof.Boot
open Spec Spec.Gate LinuxUser LinuxUserPrelude

/-- A boot socket-control call that leaves the socket history has no other observations. -/
theorem socket_control_noEmission {h : List Edge} {e : Edge} {c : Call}
    (seen : e.call = some c) (who : c.tid = pid1) (nr : c.nr = 41 ∨ c.nr = 42 ∨ c.nr = 3)
    (out : e.events.filterMap installed.vsock.output = [])
    (log : e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests)
    (noExit : e.events.filterMap (fun ev => match ev with
      | .exit pid status => some (pid, status)
      | _ => none) = [])
    (sockets : socketHistory installed (history (h ++ [e])) = socketHistory installed (history h))
    (phase : (monAt installed h).session.phase = .attest) :
    NoEmission h e.before e.decision e.after e.events :=
  boot_quiet_call seen who out log noExit (socket_control_sources seen nr log) sockets
    (socket_control_monitor seen who nr phase (attest_phase phase).1 (nsm_silent log) (.inl out))

/-- A boot heartbeat transfer with no output or recorded echo is silent. -/
theorem heartbeat_noEmission {h : List Edge} {e : Edge} {c : Call} {file : OpenFile} {id : Nat}
    (seen : e.call = some c) (who : c.tid = pid1) (nr : c.nr = 0 ∨ c.nr = 1)
    (opened : e.callFile c = some file) (target : file.target = .socket id)
    (peer : installed.vsock.peer e.before file = some (3, 9000))
    (empty : e.events = []) (log : e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests)
    (sockets : socketHistory installed (history (h ++ [e])) = socketHistory installed (history h))
    (phase : (monAt installed h).session.phase = .attest) :
    NoEmission h e.before e.decision e.after e.events := by
  have noOutput : e.events.filterMap installed.vsock.output = [] := by rw [empty]; rfl
  have noExit : e.events.filterMap (fun ev => match ev with
    | .exit pid status => some (pid, status)
    | _ => none) = [] := by rw [empty]; rfl
  have inputs : SameSources (rxAt installed h) (rxAt installed (h ++ [e])) := by
    rcases nr with read | write
    · exact boot_read_sources seen read who opened (.inr peer) log
    · exact (boot_send_open_sources seen (.inl write) log).1
  have idOf : installed.vsock.socketId file = some id := by
    change (match file.target with | .socket socket => some socket | _ => none) = _
    rw [target]
  exact boot_quiet_call seen who noOutput log noExit inputs sockets
    (heartbeat_monitor _ seen who nr opened target peer idOf phase (attest_phase phase).1
      (attest_phase phase).2 (nsm_silent log) (.inl noOutput))

end ProvableZdr.Gate.Proof.Boot
