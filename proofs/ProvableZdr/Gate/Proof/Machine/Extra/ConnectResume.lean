import ProvableZdr.Gate.LinuxLemmas.Close
import ProvableZdr.Gate.Proof.Machine.Extra.ConnectRetry
import ProvableZdr.Gate.Proof.Machine.Extra.TransferRelease
import ProvableZdr.Gate.Contracts.Boot.Replies
import ProvableZdr.Gate.Contracts.Launch.ForkInterruptResume
import ProvableZdr.Gate.Proof.Machine.ChildResume

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

/-- A successful resume step followed by the optional driver sweep still
succeeds when all KVM resources are referenced. -/
theorem resume_sweep_ok {c last : Context} {tid t value}
    (row : c.kernel.task? tid = some t) (step : (resumeStep tid).run c = .ok (value,last))
    (noKvm : VM.NoKvm last.kernel) :
    (withDriverReleaseOnCompletion tid (resumeStep tid)).run c = .ok (value,last) := by
  unfold withDriverReleaseOnCompletion
  simp only [StateT.run_bind, StateT.run_get, pure_bind, row, step]
  dsimp only [bind, Except.bind]
  split
  · change ((Driver.releaseUnheld t.space).run last >>= fun pair => .ok (value,pair.2)) = _
    have finish : (Driver.releaseUnheld t.space).run last = .ok ((),last) :=
      VM.releaseUnheld_run_of_allKvmReferenced _ _ noKvm.allKvmReferenced
    rw [finish]
    rfl
  · rfl

def connectParked (k : KernelData) (tid : Tid) (t : Task) (entry : SyscallEntry)
    (value : BitVec 64) (restart : Option Wait) : KernelData :=
  (k.setTask tid {t with phase := .syscall entry}).setTask tid
    {t with phase := .parked (entry.complete value), restartBlock := restart}

/-- The socket edit precedes the release of the saved connect reference. In
both outcomes the retry restores the original current task. -/
inductive ConnectRetryEnd (k : KernelData) (tid : Tid) (t : Task) (entry : SyscallEntry)
    (file : OpenFileId) (id : SocketId) : KernelData → Prop where
  | blocked : ConnectRetryEnd k tid t entry file id
      ((k.setTask tid {t with phase := .syscall entry}).setTask tid
        {t with phase := .blocked entry (.socket (.vsock (.connect file)))})
  | returned {tab a b state value restart released events}
      (edit : ConnectSocketChange k.sockets tab id a b) (vsock : b.protocolState = .vsock state)
      (tasks : released.tasks = (connectParked k tid t entry value restart).tasks)
      (drop : let after := {connectParked k tid t entry value restart with sockets := tab}
              after.releaseOpenFilesChecked
                ((Wait.socket (.vsock (.connect file))).releaseOrder after.openFileHeld) = .ok (released,events)) :
      ConnectRetryEnd k tid t entry file id released

private theorem statePure_apply {α : Type} (a : α) (c : Context) :
    (StateT.pure a c : Except Stop (α × Context)) = .ok (a, c) := rfl

theorem connect_step_result {c : Context} {tid t entry file opened id sock state}
    (row : c.kernel.task? tid = some t) (blocked : t.phase = .blocked entry (.socket (.vsock (.connect file))))
    (off : c.kernel.current ≠ some tid) (normal : c.answers.head? ≠ some Answer.interrupt)
    (quiet : t.signalPending = false) (clean : VM.NoKvm c.kernel)
    (unwatched : c.kernel.openFileWatchedByScanningEpoll file = false)
    (fileRow : c.kernel.openFiles.openFiles.get? file = some opened) (target : opened.target = .socket id)
    (socket : c.kernel.socket? id = some sock) (protocol : sock.protocolState = .vsock state)
    (allowed : match state with
      | .connecting _ => True
      | .failed _ e => e = .ECONNRESET
      | .connected _ _ => True
      | _ => False) :
    ∃ last, (resumeStep tid).run c = .ok (0,last) ∧ VM.NoKvm last.kernel ∧ last.answers = c.answers ∧
      ConnectRetryEnd c.kernel tid t entry file id last.kernel := by
  let wait := Wait.socket (.vsock (.connect file))
  have op : (waitOperations tid t entry (.socket (.vsock (.connect file)))).resume =
      .asCurrent (Socket.Vsock.resumeConnect file false) := rfl
  have intr : (waitOperations tid t entry (.socket (.vsock (.connect file)))).interrupt =
      some (Socket.Vsock.resumeConnect file true) := rfl
  have refuses : (waitOperations tid t entry (.socket (.vsock (.connect file)))).refusesBlockedWhileSignalPending =
      true := rfl
  have away : (c.kernel.current == some tid) = false := beq_eq_false_iff_ne.mpr off
  let caller := {t with phase := Task.Phase.syscall entry}
  let calling := {c.kernel with current := some tid}.setTask tid caller
  let active := {c with kernel := calling}
  have cur : calling.currentTask? = some caller := by
    change calling.task? tid = _
    simp [calling, task?_setTask]
  have action := connect_normal (c := active) fileRow target socket protocol allowed
    (show active.kernel.current = some tid from rfl) cur (show caller.phase = .syscall entry from rfl) quiet
  generalize actionEq : (Socket.Vsock.resumeConnect file false).run active = result at action
  cases action with
  | returned tab finalSock finalState value ordinary saved kind change =>
    have plain : value ≠ Errno.ERESTART_RESTARTBLOCK.result := by
      rintro rfl; exact absurd ordinary (by decide)
    let mid := {active with kernel.sockets := tab}
    let parked := {caller with phase := Task.Phase.parked (entry.complete value)}
    let after := {mid.kernel.setTask tid parked with current := c.kernel.current}
    have safe : VM.NoKvm after := ⟨clean.files, clean.vms⟩
    have lastFile := release_transfer (k := after) safe unwatched fileRow (.inr ⟨id,finalSock,finalState,target,saved,kind⟩)
    obtain ⟨released,events,release,taskRows,noKvm⟩ := release_single (wait := wait) safe rfl lastFile
    obtain ⟨fold, rfl⟩ := KernelData.releaseOpenFilesChecked_ok release
    let last := {mid with kernel := released, events := mid.events ++ KernelData.releaseOutputs after released}
    obtain ⟨original,edit⟩ := change
    refine ⟨last, ?_, noKvm, rfl, .returned (value := value) (restart := t.restartBlock) edit kind taskRows release⟩
    have atMid : mid.kernel.currentTask? = some caller := cur
    have now : mid.kernel.current = some tid := rfl
    have outputs : KernelData.releaseOutputs (mid.kernel.setTask tid parked) released =
        KernelData.releaseOutputs after released := KernelData.releaseOutputs_congr rfl
    change (Socket.Vsock.resumeConnect file false) ⟨calling,c.answers,c.events,c.failedGrowths,c.cpu⟩ =
      .ok (.returns value,mid) at actionEq
    change List.foldlM (fun current file => current.releaseOpenFileChecked file)
      {mid.kernel.setTask tid parked with current := c.kernel.current}
      ((Wait.socket (.vsock (.connect file))).releaseOrder
        ({mid.kernel.setTask tid parked with current := c.kernel.current} : KernelData).openFileHeld) =
      .ok released at fold
    simp [resumeStep, row, blocked, away, op, intr, refuses, readIfNext, peekAnswer?, normal,
      setKernel, setReleased_eq, getCurrent, getCurrentTask, modifyCurrentTask, modifyKernel,
      get, getThe, MonadStateOf.get, StateT.get, bind, StateT.bind, modify, modifyGet,
      MonadStateOf.modifyGet, StateT.modifyGet, pure, StateT.pure, StateT.run, Except.bind, Except.pure,
      liftM, MonadLiftT.monadLift, MonadLift.monadLift, StateT.lift, statePure_apply,
      show ({c.kernel with current := some tid}.setTask tid {t with phase := .syscall entry}) = calling from rfl,
      actionEq, atMid, now, ordinary, plain, caller, parked, fold, outputs, last]
  | blocked =>
    let again := calling.setTask tid {caller with phase := .blocked entry wait}
    let mid := {active with kernel := again}
    let after := {again with current := c.kernel.current}
    have seen : mid.kernel.currentTask? = some {caller with phase := .blocked entry wait} := by
      change again.task? tid = _
      simp [again, task?_setTask]
    have safe : VM.NoKvm after := ⟨clean.files, clean.vms⟩
    have retained := held_by_wait (k := after) (tid := tid) seen
      (show ({caller with phase := .blocked entry wait} : Task).heldWait = some wait from rfl)
      (show file ∈ wait.references by simp [wait,Wait.references,SocketWait.references])
    have order : (Wait.socket (.vsock (.connect file))).releaseOrder
        ({again with current := c.kernel.current} : KernelData).openFileHeld = [] := by
      simp only [Wait.releaseOrder,Wait.references,SocketWait.references,List.filter_cons,
        show ({again with current := c.kernel.current} : KernelData).openFileHeld file = true from retained,
        Bool.not_true,Bool.false_eq_true,↓reduceIte,List.filter_nil]
    have outputs : KernelData.releaseOutputs again {again with current := c.kernel.current} = [] :=
      KernelData.releaseOutputs_of_sockets rfl
    -- The resume step folds the release over `mid.kernel` (definitionally `again`).
    have fold : List.foldlM (fun current file => current.releaseOpenFileChecked file)
        {mid.kernel with current := c.kernel.current}
        ((Wait.socket (.vsock (.connect file))).releaseOrder
          ({mid.kernel with current := c.kernel.current} : KernelData).openFileHeld) = .ok after := by
      change List.foldlM _ _ ((Wait.socket (.vsock (.connect file))).releaseOrder
        ({again with current := c.kernel.current} : KernelData).openFileHeld) = _
      rw [order]
      rfl
    have outputs' : KernelData.releaseOutputs mid.kernel after = [] := outputs
    let last := {mid with kernel := after, events := mid.events ++ []}
    refine ⟨last, ?_, safe, rfl, .blocked⟩
    change (Socket.Vsock.resumeConnect file false) ⟨calling,c.answers,c.events,c.failedGrowths,c.cpu⟩ =
      .ok (.blocked,mid) at actionEq
    simp [resumeStep, row, blocked, away, op, intr, refuses, readIfNext, peekAnswer?, normal,
      setKernel, setReleased_eq, getCurrentTask, quiet, get, getThe, MonadStateOf.get, StateT.get,
      bind, StateT.bind, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure, StateT.pure,
      StateT.run, Except.bind, Except.pure, liftM, MonadLiftT.monadLift, MonadLift.monadLift, StateT.lift,
      statePure_apply,
      show ({c.kernel with current := some tid}.setTask tid {t with phase := .syscall entry}) = calling from rfl,
      actionEq, seen, order, outputs, fold, outputs', last]

/-- PID 1 has no pending signal, and a normal VSOCK connect retry consumes
no choices. An accepted retry therefore carries an empty answer packet. -/
theorem connect_answers_empty {h s u t entry file answers es} (stop : KernelStop h s) (mi : MachineInv s)
    (found : s.external.task? pid1 = some t) (blocked : t.phase = .blocked entry (.socket (.vsock (.connect file))))
    (accepted : Engine.step P s (.resume pid1 answers) = .next u es) : answers = [] := by
  obtain ⟨_,facts⟩ := mi.procs
  have off := Procs.blocked_off_current facts.tasks found blocked
  have quiet := mi.pid1.pid1Quiet.not_pending found
  have normal : answers.head? ≠ some Answer.interrupt := by
    intro head
    obtain ⟨rest,rfl⟩ := List.head?_eq_some_iff.mp head
    rw [quiet_interruptible_resume_reject rest found blocked off quiet (by rfl)] at accepted
    contradiction
  obtain ⟨opened,id,sock,state,fileRow,target,socket,vsock,allowed⟩ := connectSource stop found blocked (.inl rfl)
  have protocol : sock.protocolState = .vsock state := by
    unfold LinuxUser.Socket.vsockState? at vsock
    split at vsock <;> cases vsock <;> assumption
  let c : Context := ⟨s.external,answers,[],none,Engine.cpuInfo P⟩
  let before := {c with failedGrowths := some []}
  obtain ⟨last,body,clean,unconsumed,_⟩ := connect_step_result (c := before) found blocked off normal quiet mi.pid1.noKvm
    (transfer_unwatched stop.files file) fileRow target socket protocol (by cases state <;> exact allowed)
  have wrapped := resume_sweep_ok (c := before) found body clean
  have grow := VM.growingStacks_run_ok (withDriverReleaseOnCompletion pid1 (resumeStep pid1)) c last 0 wrapped
  obtain ⟨r,raw,_⟩ := Resume.resume_cases accepted
  change Syscalls.run _ _ (growingStacks (withDriverReleaseOnCompletion pid1 (resumeStep pid1))) _ = _ at raw
  simp only [Syscalls.run,runOutcome,StateT.run_map] at raw
  unfold c at grow
  rw [grow] at raw
  dsimp only [bind,Except.bind,Functor.map,Except.map] at raw
  change last.answers = answers at unconsumed
  cases answers with
  | nil => rfl
  | cons choice rest => simp [unconsumed] at raw

/-- The complete normal PID-1 VSOCK connect retry reaches a kernel result for
every valid retained connect state. Only surplus answers can stop the outer run. -/
theorem connect_stop_of_field {h s w t entry file answers why} (inv : Invariant installed h s w)
    (field : KernelStop h s) (row : s.external.task? pid1 = some t)
    (blocked : t.phase = .blocked entry (.socket (.vsock (.connect file)))) (off : s.external.current ≠ some pid1)
    (normal : answers.head? ≠ some Answer.interrupt)
    (raw : Syscalls.run s.external answers (resume pid1) (Engine.cpuInfo P) = .error why) : Boot.QuietStop why := by
  obtain ⟨opened,id,sock,state,fileRow,target,socket,vsock,allowed⟩ := connectSource field row blocked (.inl rfl)
  have protocol : sock.protocolState = .vsock state := by
    unfold LinuxUser.Socket.vsockState? at vsock
    split at vsock <;> cases vsock <;> assumption
  let c : Context := ⟨s.external,answers,[],none,Engine.cpuInfo P⟩
  let before := {c with failedGrowths := some []}
  obtain ⟨last,step,clean,_,_⟩ := connect_step_result (c := before) row blocked off normal
    (inv.endpoint.pid1Quiet.not_pending row) inv.endpoint.noKvm (transfer_unwatched field.files file)
    fileRow target socket protocol (by cases state <;> exact allowed)
  have wrapped := resume_sweep_ok row step clean
  have grown := VM.growingStacks_run_ok (withDriverReleaseOnCompletion pid1 (resumeStep pid1)) c last 0 wrapped
  change Syscalls.run _ _ (growingStacks (withDriverReleaseOnCompletion pid1 (resumeStep pid1))) _ = _ at raw
  simp only [Syscalls.run, runOutcome, StateT.run_map] at raw
  unfold c at grown
  rw [grown] at raw
  dsimp only [bind, Except.bind, Functor.map, Except.map] at raw
  split at raw <;> cases raw
  exact .input _

end ProvableZdr.Gate.Proof.Extra.KernelStop
