import ProvableZdr.Gate.Proof.Machine.Extra.KernelStop

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- Operands read by a connect retry. A failed connection holds `ECONNRESET` (`socketErrors`). -/
theorem connectSource {h s tid task entry fileId} (stop : KernelStop h s)
    (found : s.external.task? tid = some task)
    (blocked : task.phase = .blocked entry (.socket (.vsock (.connect fileId))))
    (scope : tid = pid1 ∨ childExecutable s tid ≠ some 4) :
    ∃ opened id sock st, s.external.openFiles.openFiles.get? fileId = some opened ∧
      opened.target = .socket id ∧ s.external.socket? id = some sock ∧
      sock.vsockState? = some st ∧
      (match st with
        | .connecting _ => True
        | .failed _ e => e = .ECONNRESET
        | .connected _ _ => True
        | _ => False) := by
  have valid := List.all_eq_true.mp stop.sockets.1 (tid, task)
    (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found)
  simp only [Task.heldWait, blocked, SocketTable.socketWaitValid] at valid
  obtain ⟨sock, waitSocket, state⟩ := (Option.any_eq_true _ _).mp valid
  obtain ⟨st, protocol, allowed⟩ := (Option.any_eq_true _ _).mp state
  have named : ∃ opened id, s.external.openFiles.openFiles.get? fileId = some opened ∧
      opened.target = .socket id ∧ s.external.socket? id = some sock := by
    unfold SocketTable.waitSocket? at waitSocket
    obtain ⟨opened, file, lookup⟩ := Option.bind_eq_some_iff.mp waitSocket
    obtain ⟨_, _, targetLookup⟩ := Option.bind_eq_some_iff.mp lookup
    cases target : opened.target <;> rw [target] at targetLookup <;> try contradiction
    rename_i id
    exact ⟨opened, id, file, target, targetLookup⟩
  obtain ⟨opened, id, openedAt, target, socket⟩ := named
  refine ⟨opened, id, sock, st, openedAt, target, socket, protocol, ?_⟩
  cases st with
  | unconnected => contradiction
  | connecting peer => trivial
  | failed peer e => exact stop.sockets.2 id sock socket peer e protocol
  | connected peer q => trivial

open LinuxUser.Syscalls in
/-- A normal retry of a failed connection returns the connection's error without consuming an
answer and leaves the socket unconnected. -/
theorem retryFailed {ctx : Context} {file opened id sock peer err task}
    (held : ctx.kernel.openFiles.openFiles.get? file = some opened)
    (target : opened.target = .socket id) (socket : ctx.kernel.socket? id = some sock)
    (failed : sock.protocolState = .vsock (.failed peer err))
    (row : ctx.kernel.currentTask? = some task) (quiet : task.signalPending = false) :
    (Syscalls.Socket.Vsock.resumeConnect file false).run ctx =
      .ok (.returns err.result,
        {ctx with kernel.sockets := ctx.kernel.sockets.modify id fun s => {s with protocolState := .vsock .unconnected}}) := by
  have endpoint : ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.held) file).run ctx =
      .ok ((id,sock,.failed peer err),ctx) := by
    change ((do let (i,sk) ← Syscalls.Socket.heldSocket file
                let .vsock state := sk.protocolState
                pure (i,sk,state)) : SysM _).run ctx = _
    simp only [Syscalls.Socket.heldSocket, StateT.run_bind, StateT.run_get, pure_bind,
      held, target, OpenTarget.testSocket, socket, StateT.run_pure, failed]
    rfl
  unfold Syscalls.Socket.Vsock.resumeConnect
  rw [StateT.run_bind, endpoint]
  simp [getCurrentTask, row, quiet, modifyKernel, bind, StateT.bind, pure, StateT.pure, get, getThe,
    MonadStateOf.get, StateT.get, StateT.run, Except.bind, Except.pure]
  <;> rfl

end ProvableZdr.Gate.Proof.Extra.KernelStop
