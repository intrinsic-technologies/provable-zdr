import ProvableZdr.Gate.Contracts.Wire.WriteLivePacket

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser LinuxUser.Syscalls LinuxUserProofs

/-- Classify the initial write on a live stream using its allocation and copy answers. -/
theorem first_live_write_outcome {h s w answers u es c pre issued old ch f next b j sock peer q}
    (inv : Invariant installed h s w) (mi : MachineInv s)
    (p : PendingSend installed h ⟨s,.reply answers,u,es⟩ c w pre issued old ch f next b j)
    (path : ReadyWritePath h pre issued) (step : Engine.step P s (.reply answers) = .next u es)
    (call : (Edge.mk s (.reply answers) u es).call = some c) (pid : c.tid = pid1) (nr : c.nr = 1)
    (socket : s.external.socket? ch.socket = some sock) (protocol : sock.protocolState = .vsock (.connected peer q))
    (openWrite : sock.shutdown.write = false) (openPeer : q.peerReadShut = false) : WriteOutcome h pre issued ⟨s,.reply answers,u,es⟩ c ch f := by
  obtain ⟨caller,ref,number,args⟩ := initial_write_call call pid nr
  obtain ⟨table,desc,file,sock',peer',q',tab,lookup,_,opened,seen,target,found,connected,_,port⟩ :=
    initial_session_socket p.fd pid caller.selected
  cases Option.some.inj (found.symm.trans socket)
  cases connected.symm.trans protocol
  have task : s.external.task? pid1 = some caller.task := Option.get_mem caller.present
  obtain ⟨r,executed,_⟩ := Attempt.reply_exec ref (mi.seccomp pid1 caller.task task) step
  rw [number,args] at executed
  apply first_write_packet inv mi p path step call pid nr
  intro other sk remote st called writable held transport
  cases Option.some.inj (seen.symm.trans called)
  cases Option.some.inj (found.symm.trans held)
  cases connected.symm.trans transport
  exact live_write_packet inv p caller tab lookup opened target writable found connected openWrite
    openPeer (by intro bad; rw [bad] at port; contradiction) executed

end ProvableZdr.Gate.Contracts.Wire
