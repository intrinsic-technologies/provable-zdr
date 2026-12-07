import ProvableZdr.Gate.Proof.Machine.Extra.TransferAttempt
import ProvableZdr.Gate.Proof.Machine.Extra.ReceiveQueue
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

/-- PID 1's first retry of a parked VSOCK receive with queued data, at the kernel it parked in,
stops quietly and never asks for stack growth: the parked buffer is one span of writable BSS. -/
private theorem queued_stop {h s cursor t entry it k packet why}
    (inv : Invariant installed h s cursor) (mi : MachineInv s) (field : KernelStop h s)
    (found : s.external.task? pid1 = some t) (blocked : t.phase = .blocked entry (.socket (.vsock (.receive it))))
    (queued : receiveQueueEmpty s.external it.file = false) (same : k = s.external)
    (failed : (withDriverReleaseOnCompletion pid1 (resumeStep pid1)).run (retryCtx k packet) = .error why) :
    Boot.QuietStop why ∧ ∀ sid start count left, why ≠ .input (.grewStack sid start count left) := by
  have grown : KernelFrame.Grows s.external k := by subst same; exact .refl
  let c := retryCtx k packet
  let active := transferCaller c t entry
  let caller := {t with phase := Task.Phase.syscall entry}
  let calling := {k with current := some pid1}.setTask pid1 caller
  obtain ⟨⟨pos,flags⟩,opened,id,sock,peer,q,file,target,socket,proto,waited⟩ :=
    transfer_socket_source field false found blocked
  have data : q.received.isEmpty = false := by
    simpa [receiveQueueEmpty,waited,LinuxUser.Socket.vsockState?,proto] using queued
  have tables := grown.induct_state (A := Contracts.Attempt.SameTables s.external) (.refl _) fun v i a n r _ old =>
    old.trans (Contracts.Attempt.sameTables_grow v i a n r.permissions r.kind)
  have sockets : k.sockets = s.external.sockets := grown.induct_state (A := fun v => v.sockets = s.external.sockets)
    rfl (by intro v i a l r _ old; unfold StackGrowth.grow; split <;> exact old)
  have hit : k.task? pid1 = some t := by simpa only [KernelData.task?,tables.tasks] using found
  obtain ⟨_,facts⟩ := mi.procs
  have off : k.current ≠ some pid1 := tables.current ▸ Procs.blocked_off_current facts.tasks found blocked
  have quiet := mi.pid1.pid1Quiet.not_pending found
  have op : waitOperations pid1 t entry (.socket (.vsock (.receive it))) =
      ⟨.asCurrent (Socket.Vsock.resumeTransfer it false false),some (Socket.Vsock.resumeTransfer it false true),true⟩ := rfl
  by_cases intr : packet.head? = some Answer.interrupt
  · obtain ⟨tail,rfl⟩ := List.head?_eq_some_iff.mp intr
    have denied : (withDriverReleaseOnCompletion pid1 (resumeStep pid1)).run (retryCtx k (.interrupt :: tail)) =
        .error (.input .invalid) := by
      simp [retryCtx,withDriverReleaseOnCompletion,resumeStep,hit,blocked,off,op,quiet,ifNextInterrupt k tail,readAnswer,bind,StateT.bind,
        get,getThe,MonadStateOf.get,StateT.get,pure,StateT.pure,StateT.run,Except.bind,Except.pure,
        throw,throwThe,MonadExceptOf.throw,StateT.lift,set,MonadStateOf.set,StateT.set]
    cases Except.error.inj (denied.symm.trans failed)
    exact ⟨.input _,fun _ _ _ _ eq => by cases eq⟩
  have parent := inv.endpoint.refined.machine.images.taskSpace _ found
  obtain ⟨_,_,_,sp,_,initial,_⟩ := inv.endpoint.refined.machine.images.source
  obtain ⟨now,atSpace⟩ := Option.isSome_iff_exists.mp
    ((privconst% ProvableZdr.Gate.Proof.Machine.Extra.PipeReadRetry ProvableZdr.Gate.Proof.Extra.KernelStop.growth_space)
      grown (Option.isSome_of_eq_some initial))
  have atCaller : active.kernel.currentTask? = some caller := by
    change (KernelData.setTask _ pid1 caller).task? pid1 = _; simp [task?_setTask]
  have space : active.kernel.currentSpace? = some now := by
    unfold KernelData.currentSpace?
    rw [atCaller]
    change k.space? t.space = some now
    rw [parent]; exact atSpace
  have pages := WriteStep.pages_after_growth inv grown
  have activePages : WriterPages active.kernel := ⟨pages.anonymous,fun _ _ _ _ _ _ _ _ no => no⟩
  have fileRow : active.kernel.openFiles.openFiles.get? it.file = some opened := by
    change k.openFiles.openFiles.get? it.file = _; rw [tables.openFiles]; exact file
  have socketRow : active.kernel.socket? id = some sock := by
    change k.sockets.socket? id = _; rw [sockets]; exact socket
  have conn : Contracts.Wire.Connected active it id sock peer q := ⟨⟨_,fileRow,target⟩,socketRow,proto⟩
  obtain ⟨a,single,inBss⟩ := (field.blocked _ _ _ _ found blocked (.inl rfl)).1.2
  have top : a + it.remaining ≤ 0x554728 := by
    have last := inBss (it.remaining - 1) (by omega)
    unfold Pid1BssAddress at last
    omega
  have fits : a + it.remaining ≤ Memory.Range.taskSize := by
    change a + it.remaining ≤ 2 ^ 47 - 4096
    omega
  have hsp : s.external.space? ⟨0⟩ = some now := by rw [← same]; exact atSpace
  have access : ∀ n ≤ it.remaining, now.accessiblePrefix active.kernel.backing .write a n = n :=
    fun n le => bss_full inv hsp space (by change k.backing = s.external.backing; rw [same]) a n
      (fun j lt => inBss j (by omega))
  have walk := receive_queue_walk active rfl conn true rfl rfl (Nat.ne_of_gt pos) data activePages atCaller parent
    space (by intro nope; cases nope) single fits access
  have body : (Socket.Vsock.resumeTransfer it false false).run active = (Socket.Vsock.receive it true).run active := by
    have task : getCurrentTask.run active = .ok (caller,active) := by
      simp [getCurrentTask,StateT.run_bind,StateT.run_get,atCaller,StateT.run_pure]; rfl
    unfold Socket.Vsock.resumeTransfer
    rw [StateT.run_bind,task,Contracts.Wire.ok_bind]
    change (if t.signalPending then _ else Socket.Vsock.receive it true).run active = _
    rw [quiet]
    rfl
  cases run : (Socket.Vsock.receive it true).run active with
  | error error =>
    rw [run] at walk
    have action := body.trans run
    change (Socket.Vsock.resumeTransfer it false false) ⟨calling,packet,[],some [],Engine.cpuInfo P⟩ = .error error at action
    have denied : (withDriverReleaseOnCompletion pid1 (resumeStep pid1)).run (retryCtx k packet) = .error error := by
      simp [retryCtx,withDriverReleaseOnCompletion,resumeStep,hit,blocked,off,op,intr,ifNextOther k intr,setKernel,
        modify,modifyGet,MonadStateOf.modifyGet,StateT.modifyGet,bind,StateT.bind,get,getThe,MonadStateOf.get,
        StateT.get,pure,StateT.pure,StateT.run,Except.bind,Except.pure,
        show ({k with current := some pid1}.setTask pid1 {t with phase := .syscall entry}) = calling from rfl,action]
    cases Except.error.inj (denied.symm.trans failed)
    exact ⟨walk.1.quiet,walk.2⟩
  | ok pair =>
    obtain ⟨out,mid⟩ := pair
    rw [run] at walk
    obtain ⟨value,rfl,ordinary⟩ := receive_queue_ordinary conn (Nat.ne_of_gt pos) data
      (field.blocked _ _ _ _ found blocked (.inl rfl)).1.1.1 run
    have src := walk.1.core
    have files : mid.kernel.openFiles = s.external.openFiles := by rw [src]; exact tables.openFiles
    have free : VM.NoKvm mid.kernel := Contracts.Attempt.noKvm_of_tables mi.pid1.noKvm files (by rw [src]; exact tables.kvm)
    have unwatched : mid.kernel.openFileWatchedByScanningEpoll it.file = false := by
      simpa only [KernelData.openFileWatchedByScanningEpoll,files] using transfer_unwatched field.files it.file
    obtain ⟨cur,p,q',live,protocol⟩ := walk.1.endpoint
    obtain ⟨last,step,noDrivers⟩ := transfer_return_finish (c := c) (mid := mid) (sending := false)
      hit blocked off intr free unwatched (files ▸ file) target live protocol
      (by rw [src]; exact atCaller) (by rw [src]; rfl) ordinary (body.trans run)
    have good := resume_sweep_ok hit step noDrivers
    rw [good] at failed
    contradiction

/-- A stopped VSOCK receive retry by PID 1 has a quiet stop for every normal retry
packet and queue, including stack growth and faults after a successful prefix. -/
theorem vsock_receive_stop {h s cursor t entry it answers why} (inv : Invariant installed h s cursor)
    (mi : MachineInv s) (field : KernelStop h s) (found : s.external.task? pid1 = some t)
    (blocked : t.phase = .blocked entry (.socket (.vsock (.receive it)))) (normal : answers.head? ≠ some Answer.interrupt)
    (raw : Syscalls.run s.external answers (resume pid1) (Engine.cpuInfo P) = .error why) : Boot.QuietStop why := by
  cases empty : receiveQueueEmpty s.external it.file with
  | true => exact empty_receive_stop mi field found blocked normal empty raw
  | false =>
    -- The first attempt runs at the parked kernel and never asks for stack growth, so
    -- `growingStacks` stops with it.
    let ctx : Context := ⟨s.external,answers,[],none,Engine.cpuInfo P⟩
    let body := withDriverReleaseOnCompletion pid1 (resumeStep pid1)
    change runOutcome s.external answers (Outcome.returns <$> growingStacks body) (Engine.cpuInfo P) = _ at raw
    simp only [runOutcome,StateT.run_map] at raw
    cases first : body.run (retryCtx s.external answers) with
    | error stopped =>
      obtain ⟨quiet,notGrow⟩ := queued_stop inv mi field found blocked empty rfl first
      have ran := VM.growingStacks_run_error body ctx stopped first notGrow
      change (growingStacks body).run ⟨s.external,answers,[],none,Engine.cpuInfo P⟩ = _ at ran
      rw [ran] at raw
      cases raw
      exact quiet
    | ok pair =>
      obtain ⟨_,last⟩ := pair
      have ran := VM.growingStacks_run_ok body ctx _ _ first
      change (growingStacks body).run ⟨s.external,answers,[],none,Engine.cpuInfo P⟩ = _ at ran
      rw [ran] at raw
      dsimp only [bind,Except.bind,Functor.map,Except.map] at raw
      split at raw <;> cases raw
      exact .input _

end ProvableZdr.Gate.Proof.Extra.KernelStop
