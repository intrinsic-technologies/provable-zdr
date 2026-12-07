import ProvableZdr.Gate.Proof.Invariant
import ProvableZdr.Gate.Contracts.Attempt.Private
import ProvableZdr.Gate.LinuxLemmas.Socket

namespace ProvableZdr.Gate.Proof.Boot
open Spec Spec.Gate LinuxUser

expose_eqn ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.fileStep as boot_file_step_eq

/-- In the boot prefix, a stream byte on the heartbeat socket touches
neither the framed session nor the monitor's validity or resource counters. -/
theorem heartbeat_monitor {m : Model} (a : Monitor) {e : Edge} {c : Call}
    {file : OpenFile} {sock : Nat}
    (call : e.call = some c) (parent : c.tid = pid1) (method : c.nr = 0 ∨ c.nr = 1)
    (fd : e.callFile c = some file) (target : file.target = .socket sock)
    (peer : m.vsock.peer e.before file = some (3,9000)) (id : m.vsock.socketId file = some sock)
    (phase : a.session.phase = .attest) (idle : a.active = none) (live : a.terminalKill = false)
    (ns : m.nsm.observe e = ([],[])) (output : e.events.filterMap m.vsock.output = [] ∨
      ∃ bs, e.events.filterMap m.vsock.output = [.stream sock bs]) : observe m a e = a := by
  cases result : c.result <;> rcases method with nr | nr <;>
    rcases output with emitted | ⟨bs,emitted⟩ <;>
    simp [observe,call,parent,nr,emitted,ns,fd,target,peer,id,idle,phase,live,result,
      boot_file_step_eq,Id.run,bind,pure,forIn]

/-- The observer ignores a marker read regardless of its return, including
EOF, an error and a partial byte transfer. -/
theorem marker_monitor (a : Monitor) {e : Edge} {c : Call} {f : OpenFile}
    (call : e.call = some c) (parent : c.tid = pid1) (read : c.nr = 0)
    (fd : e.callFile c = some f) (target : f.target = .file 6) (phase : a.session.phase = .attest)
    (idle : a.active = none) (output : e.events.filterMap installed.vsock.output = [])
    (ns : installed.nsm.observe e = ([],[])) : observe installed a e = a := by
  have peer : installed.vsock.peer e.before f = none := by
    rw [LinuxLemmas.peer_eq, target]; rfl
  cases result : c.result <;>
    simp [observe,call,parent,read,fd,peer,phase,idle,output,ns,result,
      boot_file_step_eq,Id.run,bind,pure,forIn]

/-- The two measured boot opens have ordinary flags. They leave the monitor
in its initial phase on success, rejection by the filesystem, or a short read of the path. -/
theorem open_monitor {a : Monitor} {e : Edge} {c : Call}
    (call : e.call = some c) (pid : c.tid = pid1) (nr : c.nr = 2) (flags : c.args.arg2 ≠ 0x80201)
    (phase : a.session.phase = .attest) (idle : a.active = none)
    (out : e.events.filterMap installed.vsock.output = []) (ns : installed.nsm.observe e = ([],[])) :
    observe installed a e = a := by
  cases res : c.result <;> simp [observe,call,pid,nr,phase,idle,out,ns,res,
    boot_file_step_eq,Id.run,bind,pure,forIn]
  exact fun eq => (flags eq).elim

/-- Socket acquisition, close and connect may change the socket ledger while
the boot monitor still awaits the first framed request. -/
theorem socket_control_monitor {a : Monitor} {e : Edge} {c : Call}
    (call : e.call = some c) (pid : c.tid = pid1)
    (nr : c.nr = 41 ∨ c.nr = 42 ∨ c.nr = 3)
    (phase : a.session.phase = .attest) (idle : a.active = none)
    (ns : installed.nsm.observe e = ([],[]))
    (output : e.events.filterMap installed.vsock.output = [] ∨
      (∃ id port, e.events.filterMap installed.vsock.output = [.connect id 3 port false]) ∨
      ∃ id, e.events.filterMap installed.vsock.output = [.close id]) :
    observe installed a e = a := by
  cases res : c.result <;> rcases nr with n | n | n <;>
    rcases output with out | ⟨id,port,out⟩ | ⟨id,out⟩ <;>
    simp [observe,call,pid,n,phase,idle,ns,out,res,boot_file_step_eq,Id.run,bind,pure,forIn]

end ProvableZdr.Gate.Proof.Boot
