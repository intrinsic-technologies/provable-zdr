import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.MarkerCalls.Fresh
import ProvableZdr.Gate.Contracts.Boot.EmissionMonitor
import ProvableZdr.Gate.Contracts.Boot.AttestPhase
import ProvableZdr.Gate.Contracts.Reply.MonitorWindow

/-! # Boot ledger: the observer across a marker-group call edge

`call_phase`: a PID-1 `read` of the marker (or of no description), an `open` with boot flags,
a `close` or an `mmap`, with no socket output, keeps the observer's phase while it awaits the
first framed request. The NSM log may have grown (the observer then only clears `valid`); a
reply is fed only for an `ioctl` (`nsm_quiet`). `none_phase`: the same for an edge with no
call. -/

namespace ProvableZdr.Gate.Proof.Boot
open Spec Spec.Gate LinuxUser LinuxUserPrelude

namespace K2a

theorem call_phase {a : Monitor} {e : Edge} {c : Call} (call : e.call = some c)
    (pid : c.tid = pid1) (nr : c.nr = 0 ∨ c.nr = 2 ∨ c.nr = 3 ∨ c.nr = 9)
    (flags : c.nr = 2 → c.args.arg2 ≠ 0x80201)
    (file : c.nr = 0 → ∀ f, e.callFile c = some f → f.target = .file 6)
    (phase : a.session.phase = .attest) (idle : a.active = none)
    (out : e.events.filterMap installed.vsock.output = []) :
    (observe installed a e).session.phase = a.session.phase := by
  have replies : (installed.nsm.observe e).2 = [] :=
    Contracts.Reply.nsm_quiet call (by omega)
  have obs : installed.nsm.observe e = ((installed.nsm.observe e).1, []) := by
    rw [← replies]
  generalize (installed.nsm.observe e).1 = reqs at obs
  have peerNone : ∀ f, c.nr = 0 → e.callFile c = some f → installed.vsock.peer e.before f = none := by
    intro f read got
    have target := file read f got
    rw [LinuxLemmas.peer_eq]
    change (do
      let s ← e.before.external.socketForTarget? f.target
      let .connected remote _ ← s.vsockState? | none
      return (remote.cid.toNat, remote.port.toNat)) = none
    rw [target]; rfl
  rcases nr with n | n | n | n
  · cases hf : e.callFile c with
    | none =>
      cases res : c.result <;>
        simp [observe, call, pid, n, out, obs, hf, phase, idle, res, boot_file_step_eq, Id.run,
          bind, pure, forIn] <;> (try split) <;> exact phase
    | some f =>
      have peer := peerNone f n hf
      cases res : c.result <;>
        simp [observe, call, pid, n, out, obs, hf, peer, phase, idle, res, boot_file_step_eq,
          Id.run, bind, pure, forIn] <;> (try split) <;> exact phase
  · have fl : ¬ c.args.arg2 = 524801#64 := flags n
    cases res : c.result <;>
      simp [observe, call, pid, n, out, obs, phase, idle, res, boot_file_step_eq, Id.run, bind,
        pure, forIn, fl] <;> (repeat' split) <;> first | exact phase | exact absurd ‹_› fl
  · cases res : c.result <;>
      simp [observe, call, pid, n, out, obs, phase, idle, res, boot_file_step_eq, Id.run, bind,
        pure, forIn] <;> (try split) <;> exact phase
  · cases res : c.result <;>
      simp [observe, call, pid, n, out, obs, phase, idle, res, boot_file_step_eq, Id.run, bind,
        pure, forIn] <;> (try split) <;> exact phase

/-- An edge with no call, no socket output and an unchanged NSM log keeps the observer. -/
theorem none_phase {a : Monitor} {e : Edge} (call : e.call = none)
    (out : e.events.filterMap installed.vsock.output = [])
    (log : e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests) :
    (observe installed a e).session.phase = a.session.phase := by
  have ns := nsm_silent log
  simp [observe, call, out, ns, Id.run, bind, pure, forIn]

end K2a
end ProvableZdr.Gate.Proof.Boot
