import ProvableZdr.Gate.Contracts.Wire.ReturningPacket
import ProvableZdr.Gate.Contracts.Wire.SendPacket
import ProvableZdr.Gate.Contracts.Wire.AttestRequestMemory
import ProvableZdr.Gate.Contracts.Wire.KillHistory
import ProvableZdr.Gate.Contracts.Wire.SocketRoute
import LinuxUserProofs.Process.SocketEnvironment

namespace ProvableZdr.Gate.Contracts.Wire
open LinuxUser LinuxUser.Syscalls

/-- A scalar VSOCK transfer passes its answers to the VSOCK handler unchanged. -/
theorem transfer_of_vsock {k : KernelData} {iter : SocketTransfer} {opened : OpenFile}
    {id : SocketId} {sock : LinuxUser.Socket} {state : Socket.VsockState}
    {answers : List Syscalls.Answer} {cpu : Syscalls.CpuInfo} {growths : Option (List (AddressSpaceId × Nat))} {result}
    (file : k.openFiles.openFiles.get? iter.file = some opened) (target : opened.target = .socket id)
    (found : k.socket? id = some sock) (protocol : sock.protocolState = .vsock state)
    (flags : iter.flags &&& ~~~(Syscalls.Socket.Message.MSG_DONTWAIT ||| Syscalls.Socket.Message.MSG_NOSIGNAL) = 0)
    (run : (Syscalls.Socket.Vsock.send iter).run ⟨k,answers,[],growths,cpu⟩ = result) :
    (Syscalls.Socket.Transfer.send iter).run ⟨k,answers,[],growths,cpu⟩ = result := by
  let ctx : Syscalls.Context := ⟨k,answers,[],growths,cpu⟩
  have held : (Syscalls.Socket.heldSocket iter.file).run ctx = .ok ((id,sock),ctx) := by
    simp only [Syscalls.Socket.heldSocket,StateT.run_bind,StateT.run_get,pure_bind,ctx,
      file,target,OpenTarget.testSocket,found,StateT.run_pure]
    rfl
  unfold Syscalls.Socket.Transfer.send
  change (Syscalls.Socket.heldSocket iter.file >>= _).run ctx = _
  have okBind {α β : Type} (x : α) (f : α → Except Stop β) : (Except.ok x >>= f) = f x := rfl
  rw [StateT.run_bind,held,okBind]
  simpa [protocol,flags,StateT.run_bind,okBind] using run

end ProvableZdr.Gate.Contracts.Wire
