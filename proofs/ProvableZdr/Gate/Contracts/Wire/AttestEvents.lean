import ProvableZdr.Gate.Contracts.Wire.Pending

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser

/-- A send that emitted a stream packet and blocked for more credit runs
the byte observer exactly once and has no returned-count observation. -/
theorem observe_blocked_packet {m : Model} {a : Monitor} {e : Edge} {c file id bs socket}
    (call : e.call = some c) (parent : c.tid = pid1) (write : c.nr = 1) (blocked : c.result = none)
    (fd : e.callFile c = some file) (target : file.target = .socket socket)
    (sid : m.vsock.socketId file = some id) (peer : m.vsock.peer e.before file = some (3,5000))
    (events : e.events.filterMap m.vsock.output = [.stream id bs]) (nsm : m.nsm.observe e = ([],[]))
    (live : a.terminalKill = false) : observe m a e = acceptBytes a bs := by
  simp [observe, call, parent, write, blocked, fd, target, sid, peer, events, nsm, live,
    Id.run, bind, pure, forIn]

end ProvableZdr.Gate.Contracts.Wire
