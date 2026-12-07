import ProvableZdr.Gate.Proof.Machine.Extra.Connect
import ProvableZdr.Gate.Proof.Machine.Extra.ConnectSocketChange

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

/-- A quiet connect retry either reinstates the same wait or returns an ordinary
result. The latter changes only sockets and retains the named VSOCK endpoint. -/
inductive ConnectResult (c : Context) (tid : Tid) (task : Task) (entry : SyscallEntry)
    (file : OpenFileId) (id : SocketId) : Except Stop (Outcome × Context) → Prop where
  | blocked : ConnectResult c tid task entry file id (.ok (.blocked,
      {c with kernel := c.kernel.setTask tid {task with phase := .blocked entry (.socket (.vsock (.connect file)))}}))
  | returned (sockets : SocketTable) (sock : LinuxUser.Socket) (state : LinuxUser.Socket.VsockState)
      (value : BitVec 64) (ordinary : Errno.restartCode? value = none)
      (found : sockets.socket? id = some sock) (protocol : sock.protocolState = .vsock state)
      (change : ∃ original, ConnectSocketChange c.kernel.sockets sockets id original sock) :
      ConnectResult c tid task entry file id (.ok (.returns value, {c with kernel.sockets := sockets}))

private theorem at_modified (table : SocketTable) {id sock} (row : table.socket? id = some sock)
    (f : LinuxUser.Socket → LinuxUser.Socket) : (table.modify id f).socket? id = some (f sock) := by
  simp only [SocketTable.socket?, SocketTable.modify, Std.TreeMap.get?_eq_getElem?] at row ⊢
  simp [row]

private abbrev heldVsock := (privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.held)

theorem connect_normal {c : Context} {tid task entry file opened id sock state}
    (fileRow : c.kernel.openFiles.openFiles.get? file = some opened) (target : opened.target = .socket id)
    (socket : c.kernel.socket? id = some sock) (protocol : sock.protocolState = .vsock state)
    (allowed : match state with
      | .connecting _ => True
      | .failed _ e => e = .ECONNRESET
      | .connected _ _ => True
      | _ => False)
    (current : c.kernel.current = some tid) (row : c.kernel.currentTask? = some task)
    (call : task.phase = .syscall entry) (quiet : task.signalPending = false) :
    ConnectResult c tid task entry file id ((Socket.Vsock.resumeConnect file false).run c) := by
  have held : (heldVsock file).run c = .ok ((id,sock,state),c) := by
    change ((do let (i,sk) ← Socket.heldSocket file
                let .vsock state := sk.protocolState
                pure (i,sk,state)) : SysM _).run c = _
    simp only [Socket.heldSocket, StateT.run_bind, StateT.run_get, pure_bind, fileRow, target,
      OpenTarget.testSocket, socket, StateT.run_pure, protocol]
    rfl
  have inTable : c.kernel.sockets.socket? id = some sock := socket
  cases state with
  | unconnected => contradiction
  | connected peer stream =>
    have live : (Socket.Vsock.resumeConnect file false).run c = .ok (.returns 0,c) := by
      unfold Socket.Vsock.resumeConnect
      rw [StateT.run_bind, held]
      simp [getCurrentTask, row, quiet, bind, StateT.bind, StateT.run, pure, StateT.pure,
        get, getThe, MonadStateOf.get, StateT.get, Except.bind, Except.pure]
      <;> rfl
    rw [live]
    exact ConnectResult.returned _ _ _ _ rfl inTable protocol ⟨sock,.refl inTable⟩
  | failed peer err =>
    have reset : err = .ECONNRESET := allowed
    subst reset
    let clear := fun t : LinuxUser.Socket => {t with protocolState := .vsock .unconnected}
    rw [retryFailed fileRow target socket protocol row quiet]
    exact ConnectResult.returned _ _ .unconnected _ rfl (at_modified _ inTable clear) rfl
      ⟨sock,(ConnectSocketChange.refl inTable).modify clear (by intro _ _ h; cases h)
        (by simp [LinuxUser.Socket.vsockState?,protocol])⟩
  | connecting peer =>
    unfold Socket.Vsock.resumeConnect
    rw [StateT.run_bind, held]
    simp [StateT.run, getCurrentTask, quiet, row, getSyscallEntry, block, modifyCurrentTask,
      current, getCurrent, call, modifyKernel, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
      StateT.pure, pure, Except.bind, Except.pure]
    exact .blocked

end ProvableZdr.Gate.Proof.Extra.KernelStop
