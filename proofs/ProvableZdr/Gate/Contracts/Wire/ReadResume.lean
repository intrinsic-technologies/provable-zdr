import ProvableZdr.Gate.Contracts.Wire.ReadReply

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser LinuxUser.Syscalls LinuxUserProofs

/-- On a resumed read, the trace resolves the saved iterator's open description
even while PID 1 is off the CPU. Its peer identifies the connected VSOCK. -/
theorem read_resume_socket {h s w answers u es c task entry it}
    (inv : Invariant installed h s w) (site : siteAt h s = .readFrame)
    (call : (Edge.mk s (.resume pid1 answers) u es).call = some c) (pid : c.tid = pid1) (nr : c.nr = 0)
    (found : s.external.task? pid1 = some task) (wait : task.phase = .blocked entry (.socket (.vsock (.receive it))))
    (packet : List Answer) (growths : Option (List (AddressSpaceId × Nat))) (cpu : CpuInfo) :
    ∃ id sock peer q, Connected ⟨resumeKernel s.external task entry,packet,[],growths,cpu⟩ it id sock peer q ∧
      peer.cid.toNat = 3 ∧ peer.port.toNat = 5000 := by
  have hist := nonempty_at_wire_site inv (by rw [site]; decide)
  obtain ⟨_,_,_,_,_,ch,_,_,_,fd,_⟩ := (inv.endpoint.refined.wire hist).reading _ _ _ c site call pid nr
  obtain ⟨_,_,file,observed,id,remote⟩ := fd
  have opened : s.external.openFiles.openFiles.get? it.file = some file := by
    simpa [Edge.callFile,found,Task.heldWait,wait,Wait.references,SocketWait.references,bind,Option.bind] using observed
  have target : file.target = .socket ch.socket := by
    cases ht : file.target <;> simp [installed,vsockAPI,ht] at id <;> simp_all
  rw [LinuxLemmas.peer_eq] at remote
  change ((s.external.socketForTarget? file.target).bind (fun sk =>
    sk.vsockState?.bind fun state => match state with
    | .connected peer _ => some (peer.cid.toNat,peer.port.toNat)
    | _ => none)) = some (3,5000) at remote
  rw [target] at remote
  obtain ⟨sock,lookup,state⟩ := Option.bind_eq_some_iff.mp remote
  obtain ⟨vs,protocol,address⟩ := Option.bind_eq_some_iff.mp state
  cases vs <;> try contradiction
  case connected peer q =>
    have connection : sock.protocolState = .vsock (.connected peer q) := by
      cases ht : sock.protocolState <;> simp [LinuxUser.Socket.vsockState?,ht] at protocol <;> simp_all
    exact ⟨ch.socket,sock,peer,q,⟨⟨file,opened,target⟩,lookup,connection⟩,Prod.mk.inj (Option.some.inj address)⟩

end ProvableZdr.Gate.Contracts.Wire
