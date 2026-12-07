import ProvableZdr.Gate.Proof.Machine.Extra.TransferAttempt
import ProvableZdr.Gate.Proof.Machine.Extra.SendPackets
import ProvableZdr.Gate.Proof.Machine.Extra.SendNoCopy
import ProvableZdr.Gate.Proof.Machine.Extra.SendReblockFinish
import ProvableZdr.Gate.Proof.Machine.Extra.CopyGrowth
import ProvableZdr.Gate.Proof.Machine.Extra.PipeReadGrowth

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

private abbrev retryCtx (k : KernelData) (packet : List Answer) : Context :=
  ⟨k,packet,[],some [],Engine.cpuInfo P⟩

/-- `resumeStep` takes the interrupt decision with `readIfNext .interrupt` (lean-x86): it
reads a leading `.interrupt` and reads nothing otherwise. -/
private theorem ifNextInterrupt (k : KernelData) (tail : List Answer) :
    readIfNext Answer.interrupt ⟨k,.interrupt :: tail,[],some [],Engine.cpuInfo P⟩ =
      .ok (true,⟨k,tail,[],some [],Engine.cpuInfo P⟩) := rfl

private theorem ifNextOther (k : KernelData) {packet : List Answer}
    (other : ¬packet.head? = some Answer.interrupt) :
    readIfNext Answer.interrupt ⟨k,packet,[],some [],Engine.cpuInfo P⟩ =
      .ok (false,⟨k,packet,[],some [],Engine.cpuInfo P⟩) := by
  have differs : (packet.head? != some Answer.interrupt) = true := by simpa using other
  simp only [readIfNext,peekAnswer?,differs,bind,StateT.bind,get,getThe,MonadStateOf.get,
    StateT.get,pure,StateT.pure,Except.bind,Except.pure,↓reduceIte]

private theorem ready_send_stop {h s t entry it k packet why}
    (mi : MachineInv s) (field : KernelStop h s)
    (found : s.external.task? pid1 = some t) (blocked : t.phase = .blocked entry (.socket (.vsock (.send it))))
    (canCopy : sendCanCopy s.external it.file = true) (grown : KernelFrame.Grows s.external k)
    (failed : (withDriverReleaseOnCompletion pid1 (resumeStep pid1)).run (retryCtx k packet) = .error why) :
    ReadStop k (retryCtx k packet) why := by
  let c := retryCtx k packet
  let active := transferCaller c t entry
  let caller := {t with phase := Task.Phase.syscall entry}
  let calling := {k with current := some pid1}.setTask pid1 caller
  obtain ⟨⟨pos,flags⟩,opened,id,sock,peer,q,file,target,socket,proto,waited⟩ :=
    transfer_socket_source field true found blocked
  have ready : sock.shutdown.write = false ∧ q.peerReadShut = false ∧ peer.port ≠ -1 := by
    simp only [sendCanCopy,waited,Option.any_some,LinuxUser.Socket.vsockState?,proto,Bool.and_eq_true,
      Bool.not_eq_true',bne_iff_ne] at canCopy
    exact ⟨canCopy.1.1.1,canCopy.1.1.2,canCopy.1.2⟩
  have tables := grown.induct_state (A := Contracts.Attempt.SameTables s.external) (.refl _) fun v i a n r _ old =>
    old.trans (Contracts.Attempt.sameTables_grow v i a n r.permissions r.kind)
  have sockets : k.sockets = s.external.sockets := grown.induct_state (A := fun v => v.sockets = s.external.sockets)
    rfl (by intro v i a l r _ old; unfold StackGrowth.grow; split <;> exact old)
  have hit : k.task? pid1 = some t := by simpa only [KernelData.task?,tables.tasks] using found
  obtain ⟨_,facts⟩ := mi.procs
  have off : k.current ≠ some pid1 := tables.current ▸ Procs.blocked_off_current facts.tasks found blocked
  have quiet := mi.pid1.pid1Quiet.not_pending found
  have op : waitOperations pid1 t entry (.socket (.vsock (.send it))) =
      ⟨.asCurrent (Socket.Vsock.resumeTransfer it true false),some (Socket.Vsock.resumeTransfer it true true),true⟩ := rfl
  by_cases intr : packet.head? = some Answer.interrupt
  · obtain ⟨tail,rfl⟩ := List.head?_eq_some_iff.mp intr
    have denied : (withDriverReleaseOnCompletion pid1 (resumeStep pid1)).run (retryCtx k (.interrupt :: tail)) =
        .error (.input .invalid) := by
      simp [retryCtx,withDriverReleaseOnCompletion,resumeStep,hit,blocked,off,op,quiet,ifNextInterrupt k tail,readAnswer,bind,StateT.bind,
        get,getThe,MonadStateOf.get,StateT.get,pure,StateT.pure,StateT.run,Except.bind,Except.pure,
        throw,throwThe,MonadExceptOf.throw,StateT.lift,set,MonadStateOf.set,StateT.set]
    cases Except.error.inj (denied.symm.trans failed)
    exact ⟨⟨.input _,fun _ _ _ _ eq => by cases eq⟩,fun _ _ _ _ eq => by cases eq⟩
  obtain ⟨sp,initial⟩ := (KernelFrame.task_resources facts.tasks found (by simp [Task.holdsResources,Task.exitWork,blocked])).2.1
  obtain ⟨now,atSpace⟩ := Option.isSome_iff_exists.mp
    ((privconst% ProvableZdr.Gate.Proof.Machine.Extra.PipeReadRetry ProvableZdr.Gate.Proof.Extra.KernelStop.growth_space)
      grown (Option.isSome_of_eq_some initial))
  have atCaller : active.kernel.currentTask? = some caller := by
    change (KernelData.setTask _ pid1 caller).task? pid1 = _; simp [task?_setTask]
  have space : active.kernel.currentSpace? = some now := by
    unfold KernelData.currentSpace?
    rw [atCaller]
    change k.space? t.space = some now
    exact atSpace
  have srcRanges := (field.blocked _ _ _ _ found blocked (.inl rfl)).1
  have ranges := CopyGrowth.copyRanges_after_growth grown
    (show copyRanges s.external t .read it.buffers it.completed it.remaining from srcRanges)
  have activeRanges : copyRanges active.kernel caller .read it.buffers it.completed it.remaining := ranges
  have fileRow : active.kernel.openFiles.openFiles.get? it.file = some opened := by
    change k.openFiles.openFiles.get? it.file = _; rw [tables.openFiles]; exact file
  have socketRow : active.kernel.socket? id = some sock := by
    change k.sockets.socket? id = _; rw [sockets]; exact socket
  have conn : Contracts.Wire.Connected active it id sock peer q := ⟨⟨_,fileRow,target⟩,socketRow,proto⟩
  have walk := send_packets_walk active conn ready.1 ready.2.1 ready.2.2 flags rfl
    atCaller rfl quiet space activeRanges (by intro nope; cases nope)
  have body : (Socket.Vsock.resumeTransfer it true false).run active = (Socket.Vsock.send it).run active :=
    Contracts.Wire.quiet_resume_send k t entry it packet (Engine.cpuInfo P) quiet
  cases run : (Socket.Vsock.send it).run active with
  | error error =>
    rw [run] at walk
    have action := body.trans run
    change (Socket.Vsock.resumeTransfer it true false) ⟨calling,packet,[],some [],Engine.cpuInfo P⟩ = .error error at action
    have denied : (withDriverReleaseOnCompletion pid1 (resumeStep pid1)).run (retryCtx k packet) = .error error := by
      simp [retryCtx,withDriverReleaseOnCompletion,resumeStep,hit,blocked,off,op,intr,ifNextOther k intr,setKernel,
        modify,modifyGet,MonadStateOf.modifyGet,StateT.modifyGet,bind,StateT.bind,get,getThe,MonadStateOf.get,
        StateT.get,pure,StateT.pure,StateT.run,Except.bind,Except.pure,
        show ({k with current := some pid1}.setTask pid1 {t with phase := .syscall entry}) = calling from rfl,action]
    cases Except.error.inj (denied.symm.trans failed)
    exact ⟨⟨walk.quiet,walk.upper⟩,walk.packet⟩
  | ok pair =>
    obtain ⟨out,mid⟩ := pair
    rw [run] at walk
    have finish (good : ∃ last, (resumeStep pid1).run c = .ok (0,last) ∧ VM.NoKvm last.kernel) : False := by
      obtain ⟨last,step,noDrivers⟩ := good
      have wrapped := resume_sweep_ok hit step noDrivers
      rw [wrapped] at failed
      contradiction
    have clean {u} (rows : SendRows active.kernel u id) : VM.NoKvm u :=
      Contracts.Attempt.noKvm_of_tables mi.pid1.noKvm (by rw [rows.core]; exact tables.openFiles)
        (by rw [rows.core]; exact tables.kvm)
    cases walk with
    | returned rows ordinary =>
      have files : mid.kernel.openFiles = s.external.openFiles := by rw [rows.core]; exact tables.openFiles
      have unwatched : mid.kernel.openFileWatchedByScanningEpoll it.file = false := by
        simpa only [KernelData.openFileWatchedByScanningEpoll,files] using transfer_unwatched field.files it.file
      obtain ⟨cur,p,q',live,protocol⟩ := rows.endpoint
      exact (finish (transfer_return_finish (c := c) (mid := mid) (sending := true) hit blocked off intr
        (clean rows) unwatched (files ▸ file) target live protocol (by rw [rows.core]; exact atCaller)
        (by rw [rows.core]; rfl) ordinary (body.trans run))).elim
    | blocked next rows sameFile reached =>
      exact (finish (send_reblock_finish (c := c) hit blocked off intr quiet
        (by rw [reached]; exact ⟨(clean rows).files,(clean rows).vms⟩) (by rw [reached]; change _ = _; rw [rows.core]; rfl)
        (by rw [reached]; simp [task?_setTask,caller]) sameFile (body.trans run))).elim

/-- Every normal send retry by PID 1 stops quietly, including a fault after
partial progress, a reblock on exhausted credit, and a final checked release. -/
theorem vsock_send_stop {h s t entry it answers why}
    (mi : MachineInv s) (field : KernelStop h s) (found : s.external.task? pid1 = some t)
    (blocked : t.phase = .blocked entry (.socket (.vsock (.send it)))) (normal : answers.head? ≠ some Answer.interrupt)
    (raw : Syscalls.run s.external answers (resume pid1) (Engine.cpuInfo P) = .error why) : Boot.QuietStop why := by
  cases ready : sendCanCopy s.external it.file with
  | false => exact send_no_copy_stop mi field found blocked normal ready raw
  | true => exact resume_stop_of_attempts (fun _ _ _ => ready_send_stop mi field found blocked ready) raw

end ProvableZdr.Gate.Proof.Extra.KernelStop
