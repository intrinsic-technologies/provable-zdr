import ProvableZdr.Gate.Contracts.Wire.ReadyCredit
import ProvableZdr.Gate.Contracts.Wire.ReadyMachine

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Socket.Message LinuxUserProofs

theorem credit_peer {s : KernelState} {id sock peer q} {before after : OpenFile}
    (sid : installed.vsock.socketId before = some id)
    (seen : installed.vsock.peer s before = some (3,5000))
    (found : s.external.socket? id = some sock) (connected : sock.protocolState = .vsock (.connected peer q))
    (target : after.target = .socket id) (count : Nat) :
    let base := if count = 0 then s.external else sentKernel s.external id peer q count
    installed.vsock.peer {s with external := base} after = some (3,5000) := by
  have old : before.target = .socket id := by
    change (match before.target with | .socket k => some k | _ => none) = some id at sid
    cases t : before.target <;> simp_all
  simp only [LinuxLemmas.peer_eq] at seen ⊢
  change (do
    let a ← s.external.socketForTarget? before.target
    let .connected r _ ← a.vsockState? | none
    return (r.cid.toNat,r.port.toNat)) = _ at seen
  simp only [old,KernelData.socketForTarget?,found,Socket.vsockState?,connected,Option.bind_some,bind,
    pure] at seen
  have lookup : (sentKernel s.external id peer q count).socket? id =
      some {sock with protocolState := .vsock (.connected peer {q with sendSpace := q.sendSpace - count})} := by
    change s.external.sockets.sockets[id]? = some sock at found
    simp [sentKernel,KernelData.modifySocket,KernelData.socket?,SocketTable.modify,SocketTable.socket?,found]
  change (do
    let a ← (if count = 0 then s.external else sentKernel s.external id peer q count).socketForTarget? after.target
    let .connected r _ ← a.vsockState? | none
    return (r.cid.toNat,r.port.toNat)) = _
  split <;> simpa only [target,KernelData.socketForTarget?,found,lookup,Socket.vsockState?,connected,
    Option.bind_some,bind,pure] using seen

/-- An accepted first write with insufficient credit retains the exact iterator.
Its successor is off CPU even when no stream event was emitted. -/
theorem frame_credit_reply_on_open {h w c pre issued old ch f next b j} {e : Edge}
    (inv : Invariant installed h e.before w)
    (p : PendingSend installed h e c w pre issued old ch f next b j)
    {caller : KernelData.PendingSyscall e.before.external pid1}
    (number : Engine.syscallNumber caller.entry.context = 1) (args : Engine.syscallArguments caller.entry.context = c.args)
    (fd : ReadyFd e.before.external c.args ch) {sock peer q}
    (found : e.before.external.socket? ch.socket = some sock) (connected : sock.protocolState = .vsock (.connected peer q))
    (writeOpen : sock.shutdown.write = false)
    (peerOpen : q.peerReadShut = false) (port : (peer.port == -1) = false)
    (short : q.sendSpace < f.encode.size) (selected : e.before.external.pendingSyscall? pid1 = some caller)
    (refresh : caller.task.rseqNotify = caller.task.rseq.isSome)
    (decision : e.decision = .reply (if q.sendSpace = 0 then [] else readyAnswers))
    (step : Engine.step P e.before e.decision = .next e.after e.events) :
    ∃ bytes, octets bytes = f.encode.extract 0 q.sendSpace ∧
      e.events = (if q.sendSpace = 0 then [] else [.socketOutput ch.socket (.stream bytes)]) ∧
      CreditBlock e.after c ch f q.sendSpace ∧ PacketKernelUpdate e.before e.after ∧
      Control.MachineControl (h ++ [e]) e.after := by
  obtain ⟨bytes,copy,run⟩ := frame_short_execution_on_open inv p number args fd found connected writeOpen peerOpen port short
  let n := q.sendSpace
  let iter := writeIterator c.args fd.entry fd.file
  let it := if n = 0 then iter else advance iter n
  let base := if n = 0 then e.before.external else sentKernel e.before.external ch.socket peer q n
  have frame : base = {e.before.external with sockets := base.sockets} := by
    dsimp only [base]; split <;> rfl
  obtain ⟨len,bufs,_⟩ := frame_iterator p fd.entry fd.file
  change iter.remaining = f.encode.size at len
  change iter.buffers = _ at bufs
  have nonempty : f.encode ≠ ByteArray.empty := by
    intro empty
    have size := wire_size f
    rw [empty] at size
    change 0 = _ at size
    omega
  obtain ⟨file,_,sid,seen⟩ := p.fd.2.2
  have loc := credit_peer sid seen found connected fd.target n
  rw [decision] at step
  obtain ⟨events,update,block⟩ := credit_block_reply (f := f) (c := c) (ch := ch) (stop := q.sendSpace) (it := it) (sockets := base.sockets)
    selected (inv.endpoint.pid1Process.seccomp caller) (by
      let output : List Event := if n = 0 then [] else [.socketOutput ch.socket (.stream bytes)]
      change execute _ _ _ _ _ = Except.ok (Syscalls.Result.mk .blocked (base.setTask pid1
        {caller.task with phase := .blocked caller.entry (.socket (.vsock (.send it)))}) output) at run
      rw [frame] at run
      exact run) step refresh (by rw [number]; rfl) args
    (by dsimp only [it]; split <;> exact fd.ofd)
    (by have fresh : iter.completed = 0 := rfl
        by_cases z : n = 0 <;> simp [it,z,advance,fresh,show q.sendSpace = n from rfl])
    (by dsimp only [it]; split <;> simp_all [advance,show iter.completed = 0 from rfl,n] <;> omega)
    (by dsimp only [it]; split <;> simp [advance,bufs,nonempty,show iter.completed = 0 from rfl,Files.advanceBuffers])
    ⟨fd.file,fd.ofd ▸ fd.opened,by change (match fd.file.target with | .socket k => some k | _ => none) = _; rw [fd.target],
      by change installed.vsock.peer {e.before with external := base} fd.file = _ at loc; rw [frame] at loc; exact loc⟩
  exact ⟨bytes,copy,events,block,update,credit_block_machine inv update block⟩

end ProvableZdr.Gate.Contracts.Wire
