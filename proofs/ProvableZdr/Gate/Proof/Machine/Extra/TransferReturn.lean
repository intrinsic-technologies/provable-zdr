import ProvableZdr.Gate.Proof.Machine.Extra.TransferReblock
import ProvableZdr.Gate.Proof.Machine.Extra.TransferSocketSource

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

def transferCaller (c : Context) (t : Task) (entry : SyscallEntry) : Context :=
  {c with kernel := {c.kernel with current := some pid1}.setTask pid1 {t with phase := .syscall entry}}

/-- An ordinary VSOCK result can be parked while its caller still has the saved entry.
The release is checked even when the waiter owned the last socket reference. -/
theorem transfer_return_finish {c mid : Context} {t entry it sending value opened id sock peer q}
    (row : c.kernel.task? pid1 = some t)
    (blocked : t.phase = .blocked entry (.socket (.vsock (if sending then .send it else .receive it))))
    (off : c.kernel.current ≠ some pid1) (normal : c.answers.head? ≠ some Answer.interrupt)
    (clean : VM.NoKvm mid.kernel) (unwatched : mid.kernel.openFileWatchedByScanningEpoll it.file = false)
    (file : mid.kernel.openFiles.openFiles.get? it.file = some opened) (target : opened.target = .socket id)
    (socket : mid.kernel.socket? id = some sock) (protocol : sock.protocolState = .vsock (.connected peer q))
    (atMid : mid.kernel.currentTask? = some {t with phase := .syscall entry}) (now : mid.kernel.current = some pid1)
    (ordinary : Errno.restartCode? value = none)
    (action : (Socket.Vsock.resumeTransfer it sending false).run (transferCaller c t entry) =
      .ok (.returns value,mid)) :
    ∃ last, (resumeStep pid1).run c = .ok (0,last) ∧ VM.NoKvm last.kernel := by
  let wait := Wait.socket (.vsock (if sending then .send it else .receive it))
  let caller := {t with phase := Task.Phase.syscall entry}
  let calling := {c.kernel with current := some pid1}.setTask pid1 caller
  let parked := {caller with phase := Task.Phase.parked (entry.complete value), restartBlock :=
    if value = Errno.ERESTART_RESTARTBLOCK.result then some wait.restartBlock else caller.restartBlock}
  let after := {mid.kernel.setTask pid1 parked with current := c.kernel.current}
  -- lean-x86: the interrupt is read with `readIfNext`, and the release is a checked
  -- `foldlM` installed by `setReleased`.
  have op : (waitOperations pid1 t entry (.socket (.vsock (if sending then .send it else .receive it)))).resume =
      .asCurrent (Socket.Vsock.resumeTransfer it sending false) := by
    cases sending <;> rfl
  have intr : (waitOperations pid1 t entry (.socket (.vsock (if sending then .send it else .receive it)))).interrupt =
      some (Socket.Vsock.resumeTransfer it sending true) := by
    cases sending <;> rfl
  have away : (c.kernel.current == some pid1) = false := beq_eq_false_iff_ne.mpr off
  have safe : VM.NoKvm after := ⟨clean.files,clean.vms⟩
  have releaseFile := release_transfer (k := after) safe unwatched file (.inr ⟨id,sock,.connected peer q,target,socket,protocol⟩)
  obtain ⟨released,events,release,_,noKvm⟩ := release_single (wait := wait) safe
    (by cases sending <;> rfl) releaseFile
  obtain ⟨fold, rfl⟩ := KernelData.releaseOpenFilesChecked_ok release
  let last := {mid with kernel := released, events := mid.events ++ KernelData.releaseOutputs after released}
  refine ⟨last,?_,noKvm⟩
  have outputs : KernelData.releaseOutputs (mid.kernel.setTask pid1 parked) released =
      KernelData.releaseOutputs after released := KernelData.releaseOutputs_congr rfl
  have statePure_apply {α : Type} (a : α) (c : Context) :
      (StateT.pure a c : Except Stop (α × Context)) = .ok (a, c) := rfl
  change (Socket.Vsock.resumeTransfer it sending false) ⟨calling,c.answers,c.events,c.failedGrowths,c.cpu⟩ =
    .ok (.returns value,mid) at action
  change List.foldlM (fun current file => current.releaseOpenFileChecked file)
    {mid.kernel.setTask pid1 parked with current := c.kernel.current}
    ((Wait.socket (.vsock (if sending then .send it else .receive it))).releaseOrder
      ({mid.kernel.setTask pid1 parked with current := c.kernel.current} : KernelData).openFileHeld) =
    .ok released at fold
  simp [resumeStep, row, blocked, away, op, intr, readIfNext, peekAnswer?, normal,
    setKernel, setReleased_eq, getCurrent, getCurrentTask, modifyCurrentTask, modifyKernel,
    get, getThe, MonadStateOf.get, StateT.get, bind, StateT.bind, modify, modifyGet,
    MonadStateOf.modifyGet, StateT.modifyGet, pure, StateT.pure, StateT.run, Except.bind, Except.pure,
    liftM, MonadLiftT.monadLift, MonadLift.monadLift, StateT.lift, statePure_apply,
    show ({c.kernel with current := some pid1}.setTask pid1 {t with phase := .syscall entry}) = calling from rfl,
    action, atMid, now, ordinary, caller, parked, wait, fold, outputs, last]

theorem transfer_count_ordinary {it : SocketTransfer} (bound : it.completed + it.remaining ≤ Files.maxRwCount) :
    Errno.restartCode? (BitVec.ofNat 64 it.completed) = none := by
  apply VM.restartCode?_eq_none_of_lt
  change it.completed + it.remaining ≤ 0x7ffff000 at bound
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

/-- When a retry immediately returns an ordinary value, the only possible outer
stop is an unused answer after parking the caller and releasing its reference. -/
theorem immediate_transfer_stop {s : KernelState} {h t entry it sending answers why opened id sock peer q value}
    (mi : MachineInv s) (field : KernelStop h s) (found : s.external.task? pid1 = some t)
    (blocked : t.phase = .blocked entry (.socket (.vsock (if sending then .send it else .receive it))))
    (normal : answers.head? ≠ some Answer.interrupt) (file : s.external.openFiles.openFiles.get? it.file = some opened)
    (target : opened.target = .socket id) (socket : s.external.socket? id = some sock)
    (proto : sock.protocolState = .vsock (.connected peer q)) (ordinary : Errno.restartCode? value = none)
    (ran : let active := transferCaller ⟨s.external,answers,[],some [],Engine.cpuInfo P⟩ t entry
           (Socket.Vsock.resumeTransfer it sending false).run active = .ok (.returns value,active))
    (raw : Syscalls.run s.external answers (resume pid1) (Engine.cpuInfo P) = .error why) : Boot.QuietStop why := by
  let c : Context := ⟨s.external,answers,[],none,Engine.cpuInfo P⟩
  let first := {c with failedGrowths := some []}
  let active := transferCaller first t entry
  obtain ⟨_,facts⟩ := mi.procs
  have off := Procs.blocked_off_current facts.tasks found blocked
  have seen : active.kernel.currentTask? = some {t with phase := .syscall entry} := by
    change (KernelData.setTask _ pid1 _).task? pid1 = _; simp [task?_setTask]
  obtain ⟨last,step,free⟩ := transfer_return_finish (mid := active) (sending := sending) (c := first) found blocked off normal
    ⟨mi.pid1.noKvm.files,mi.pid1.noKvm.vms⟩ (transfer_unwatched field.files it.file) file target socket proto seen rfl ordinary ran
  have wrapped := resume_sweep_ok found step free
  have grown := VM.growingStacks_run_ok (withDriverReleaseOnCompletion pid1 (resumeStep pid1)) c last 0 wrapped
  change Syscalls.run _ _ (growingStacks _) _ = _ at raw
  simp only [Syscalls.run,runOutcome,StateT.run_map] at raw
  unfold c at grown
  rw [grown] at raw
  dsimp only [bind,Except.bind,Functor.map,Except.map] at raw
  split at raw <;> cases raw
  exact .input _

def receiveQueueEmpty (k : KernelData) (file : OpenFileId) : Bool :=
  (k.sockets.waitSocket? k.openFiles file).any fun sock => sock.vsockState?.any fun
    | .connected _ q => q.received.isEmpty
    | _ => false

/-- A normal receive on an empty queue either reblocks or returns EOF. Leftover input
accounts for every outer error. -/
theorem empty_receive_stop {s : KernelState} {h t entry it answers why} (mi : MachineInv s) (field : KernelStop h s)
    (found : s.external.task? pid1 = some t) (blocked : t.phase = .blocked entry (.socket (.vsock (.receive it))))
    (normal : answers.head? ≠ some Answer.interrupt) (empty : receiveQueueEmpty s.external it.file = true)
    (raw : Syscalls.run s.external answers (resume pid1) (Engine.cpuInfo P) = .error why) : Boot.QuietStop why := by
  obtain ⟨⟨pos,flags⟩,opened,id,sock,peer,q,file,target,socket,proto,waited⟩ :=
    transfer_socket_source field false found blocked
  have emptyQ : q.received.isEmpty = true := by
    simpa [receiveQueueEmpty,waited,
      LinuxUser.Socket.vsockState?,proto] using empty
  have quiet := mi.pid1.pid1Quiet.not_pending found
  let c : Context := ⟨s.external,answers,[],none,Engine.cpuInfo P⟩
  let first := {c with failedGrowths := some []}
  let active := transferCaller first t entry
  have actor : getCurrentTask.run active = .ok ({t with phase := .syscall entry},active) := by
    have seen : active.kernel.currentTask? = some {t with phase := .syscall entry} := by
      change (KernelData.setTask _ pid1 _).task? pid1 = _; simp [task?_setTask]
    simp [getCurrentTask,StateT.run_bind,StateT.run_get,seen,StateT.run_pure]; rfl
  have conn : Contracts.Wire.Connected active it id sock peer q := ⟨⟨_,file,target⟩,socket,proto⟩
  have held : ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.held) it.file).run active =
      .ok ((id,sock,.connected peer q),active) := conn.held
  have action : (Socket.Vsock.resumeTransfer it false false).run active =
      (if sock.shutdown.read || q.peerWriteShut then pure (Outcome.returns 0)
       else ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.waitFor) it (.receive it))).run active := by
    unfold Socket.Vsock.resumeTransfer
    rw [StateT.run_bind,actor,Contracts.Wire.ok_bind]
    change (if t.signalPending then _ else Socket.Vsock.receive it true).run active = _
    rw [quiet]
    change (Socket.Vsock.receive it true).run active = _
    unfold Socket.Vsock.receive
    rw [StateT.run_bind,held,Contracts.Wire.ok_bind]
    simp [Nat.ne_of_gt pos,emptyQ]
  have parked (value) (ordinary : Errno.restartCode? value = none)
      (ran : (Socket.Vsock.resumeTransfer it false false).run active = .ok (.returns value,active)) : Boot.QuietStop why :=
    immediate_transfer_stop (sending := false) mi field found blocked normal file target socket proto ordinary ran raw
  by_cases shut : sock.shutdown.read || q.peerWriteShut
  · apply parked 0 (by decide)
    rw [action]
    simp only [shut,↓reduceIte]
    rfl
  · have both : sock.shutdown.read = false ∧ q.peerWriteShut = false := by simpa using shut
    exact transfer_reblock_stop (sending := false) mi found blocked normal
      ⟨opened,id,sock,peer,q,file,target,socket,proto,Nat.ne_of_gt pos,flags,emptyQ,both⟩ raw

end ProvableZdr.Gate.Proof.Extra.KernelStop
