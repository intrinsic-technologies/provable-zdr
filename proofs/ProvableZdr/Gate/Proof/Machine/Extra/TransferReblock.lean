import ProvableZdr.Gate.Proof.Machine.Extra.CloseReply
import ProvableZdr.Gate.Proof.Machine.Extra.ConnectResume
import ProvableZdr.Gate.Proof.Machine.Extra.WaitScanStep
import ProvableZdr.Gate.Proof.CrossTask
import ProvableZdr.Gate.Proof.Machine.Extra.RetryRelease

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

/-- Source conditions for a retry that immediately reblocks with the same iterator.
The receive queue is empty for a read, and send credit is zero for a write. -/
def WaitingTransfer (k : KernelData) (sending : Bool) (it : SocketTransfer) : Prop :=
  ∃ opened id sock peer q, k.openFiles.openFiles.get? it.file = some opened ∧
    opened.target = .socket id ∧ k.socket? id = some sock ∧ sock.protocolState = .vsock (.connected peer q) ∧
    it.remaining ≠ 0 ∧ it.flags &&& Socket.Message.MSG_DONTWAIT = 0 ∧
    if sending then sock.shutdown.write = false ∧ q.peerReadShut = false ∧ peer.port ≠ -1 ∧ q.sendSpace = 0
    else q.received.isEmpty = true ∧ sock.shutdown.read = false ∧ q.peerWriteShut = false

def TransferWaitingForPeer (k : KernelData) (wait : Wait) : Prop :=
  ∃ sending it, wait = .socket (.vsock (if sending then .send it else .receive it)) ∧ WaitingTransfer k sending it

private theorem transferBody {c : Context} {tid t entry it sending}
    (waiting : WaitingTransfer c.kernel sending it) (selected : c.kernel.current = some tid)
    (row : c.kernel.currentTask? = some t) (pending : t.phase = .syscall entry) (quiet : t.signalPending = false) :
    (Socket.Vsock.resumeTransfer it sending false).run c = .ok (.blocked,
      {c with kernel := c.kernel.setTask tid {t with phase := .blocked entry (.socket (.vsock (if sending then .send it else .receive it)))}}) := by
  obtain ⟨opened,id,sock,peer,q,file,target,socket,proto,pos,flags,nothing⟩ := waiting
  let endpoint := (privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.held)
  have held : (endpoint it.file).run c = .ok ((id,sock,.connected peer q),c) := by
    change ((do let (i,sk) ← Socket.heldSocket it.file
                let .vsock state := sk.protocolState
                pure (i,sk,state)) : SysM _).run c = _
    simp only [Socket.heldSocket,StateT.run_bind,StateT.run_get,pure_bind,file,target,OpenTarget.testSocket,socket,
      StateT.run_pure,proto]
    rfl
  have actor : getCurrentTask.run c = .ok (t,c) := by simp [getCurrentTask,StateT.run_bind,StateT.run_get,row,StateT.run_pure]; rfl
  have park (w : VsockWait) :
      ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.waitFor) it w).run c =
      .ok (.blocked,{c with kernel := c.kernel.setTask tid {t with phase := .blocked entry (.socket (.vsock w))}}) := by
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Socket.Vsock `LinuxUser.Syscalls.Socket.Vsock.waitFor))))
    simp [flags,quiet,row,getCurrentTask,getSyscallEntry,block,modifyCurrentTask,selected,getCurrent,pending,
      modifyKernel,bind,StateT.bind,get,getThe,MonadStateOf.get,StateT.get,StateT.pure,pure,StateT.run,Except.bind,Except.pure]
    rfl
  unfold Socket.Vsock.resumeTransfer
  rw [StateT.run_bind,actor]
  dsimp only [bind,Except.bind]
  rw [quiet]
  cases sending with
  | false =>
    obtain ⟨empty,rd,wr⟩ := nothing
    change (Socket.Vsock.receive it true).run c = _
    unfold Socket.Vsock.receive
    rw [StateT.run_bind,held]
    simp only [Bool.not_true,Bool.false_and,Bool.false_eq_true,↓reduceIte,beq_iff_eq,pos,Bool.false_or,
      empty,rd,wr,Bool.or_self,bind,Except.bind]
    exact park _
  | true =>
    obtain ⟨wr,rd,port,space⟩ := nothing
    change (Socket.Vsock.send it).run c = _
    unfold Socket.Vsock.send
    rw [StateT.run_bind,held]
    -- lean-x86: the port test reads the private `Vsock.anyPort`.
    have usable : peer.port ≠ (privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.anyPort) := port
    simp [wr,rd,usable,port,space,Socket.vsockMaxPacket,bind,Except.bind,pure]
    first
      | exact park _
      | (change (if it.remaining = 0 then pure (.returns (BitVec.ofNat 64 it.completed)) else
          (privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.waitFor) it (.send it)).run c = _
         rw [ite_eq_right pos]
         exact park _)
      | (simp only [pos,ite_false,if_false]; exact park _)

/-- On a reply that does not start with `.interrupt`, `readIfNext .interrupt` reads nothing. -/
private theorem readIfNext_skip (ctx : Context) (other : ctx.answers.head? ≠ some Answer.interrupt) :
    readIfNext Answer.interrupt ctx = .ok (false, ctx) := by
  have differs : (ctx.answers.head? != some Answer.interrupt) = true := by simpa using other
  simp only [readIfNext, peekAnswer?, differs, bind, StateT.bind, get, getThe, MonadStateOf.get,
    StateT.get, pure, StateT.pure, Except.bind, Except.pure, ↓reduceIte]

private theorem transferRun {k : KernelData} {t entry it sending answers cpu}
    (found : k.task? pid1 = some t) (blocked : t.phase = .blocked entry (.socket (.vsock (if sending then .send it else .receive it))))
    (off : k.current ≠ some pid1) (quiet : t.signalPending = false) (clean : VM.NoKvm k)
    (normal : answers.head? ≠ some Answer.interrupt) (waiting : WaitingTransfer k sending it) :
    (resume pid1).run ⟨k,answers,[],none,cpu⟩ =
      .ok (0,⟨scanKernel k t entry t.phase,answers,[],none,cpu⟩) := by
  let c : Context := ⟨k,answers,[],none,cpu⟩
  let before := {c with failedGrowths := some []}
  let wait := Wait.socket (.vsock (if sending then .send it else .receive it))
  let caller := {t with phase := Task.Phase.syscall entry}
  let calling := {k with current := some pid1}.setTask pid1 caller
  let active := {before with kernel := calling}
  let again := calling.setTask pid1 {caller with phase := .blocked entry wait}
  let mid := {active with kernel := again}
  let after := {again with current := k.current}
  let last := {before with kernel := after}
  have selected : active.kernel.currentTask? = some caller := by
    change calling.task? pid1 = _; simp [calling,task?_setTask]
  have kept : WaitingTransfer active.kernel sending it := waiting
  have action := transferBody kept (show active.kernel.current = some pid1 from rfl) selected
    (show caller.phase = .syscall entry from rfl) quiet
  have seen : mid.kernel.currentTask? = some {caller with phase := .blocked entry wait} := by
    change again.task? pid1 = _; simp [again,task?_setTask]
  have endRow : after.task? pid1 = some {caller with phase := .blocked entry wait} := by
    change again.task? pid1 = _; simp [again,task?_setTask]
  have released : (wait.releaseOrder after.openFileHeld).foldlM
      (fun current file => current.releaseOpenFileChecked file) after = .ok after := by
    rw [releaseOrder_of_reblocked (old := wait) (by cases sending <;> trivial) endRow rfl rfl]
    rfl
  have ops : waitOperations pid1 t entry (.socket (.vsock (if sending then .send it else .receive it))) =
      ⟨.asCurrent (Socket.Vsock.resumeTransfer it sending false),some (Socket.Vsock.resumeTransfer it sending true),true⟩ := by cases sending <;> rfl
  change (Socket.Vsock.resumeTransfer it sending false) ⟨calling,answers,[],some [],cpu⟩ = .ok (.blocked,mid) at action
  -- lean-x86: the interrupt choice is `readIfNext .interrupt`, which reads nothing here.
  have skip : readIfNext Answer.interrupt ⟨k,answers,[],some [],cpu⟩ = .ok (false,⟨k,answers,[],some [],cpu⟩) :=
    readIfNext_skip _ normal
  have direct : (resumeStep pid1).run before = .ok (0,last) := by
    simp [before,c,resumeStep,found,blocked,off,ops,normal,skip,
      setKernel,setReleased_eq,getCurrentTask,quiet,get,getThe,MonadStateOf.get,StateT.get,
      bind,StateT.bind,modify,modifyGet,MonadStateOf.modifyGet,StateT.modifyGet,pure,StateT.pure,StateT.run,Except.bind,
      Except.pure,liftM,MonadLiftT.monadLift,MonadLift.monadLift,StateT.lift,
      show ({k with current := some pid1}.setTask pid1 {t with phase := .syscall entry}) = calling from rfl,action,seen,last]
    erw [released]
    -- the reblocked transfer keeps every socket, so the release closes none
    have closed : mid.kernel.releaseOutputs after = [] := KernelData.releaseOutputs_of_sockets rfl
    first
      | rfl
      | (change Except.ok (0#64, {mid with kernel := after, events := mid.events ++ mid.kernel.releaseOutputs after}) = _
         rw [closed]; rfl)
      | (simp only [StateT.bind, StateT.modifyGet, StateT.pure, bind, pure, Except.bind, Except.pure, closed]
         rfl)
  have wrapped := resume_sweep_ok (c := before) found direct (show VM.NoKvm last.kernel from ⟨clean.files,clean.vms⟩)
  have growth := VM.growingStacks_run_ok (withDriverReleaseOnCompletion pid1 (resumeStep pid1)) c last 0 wrapped
  have same : {caller with phase := .blocked entry wait} = t := by cases t; simp_all [caller,wait]
  simpa only [resume,scanKernel,after,again,same,last,before,c,calling,caller] using growth

theorem transfer_reblock_stop {s : KernelState} {t entry it sending answers why} (mi : MachineInv s)
    (found : s.external.task? pid1 = some t) (blocked : t.phase = .blocked entry (.socket (.vsock (if sending then .send it else .receive it))))
    (normal : answers.head? ≠ some Answer.interrupt) (waiting : WaitingTransfer s.external sending it)
    (raw : Syscalls.run s.external answers (resume pid1) (Engine.cpuInfo P) = .error why) : Boot.QuietStop why := by
  obtain ⟨_,facts⟩ := mi.procs
  have ok := transferRun (cpu := Engine.cpuInfo P) found blocked (Procs.blocked_off_current facts.tasks found blocked)
    (mi.pid1.pid1Quiet.not_pending found) mi.pid1.noKvm normal waiting
  simp only [Syscalls.run,runOutcome,StateT.run_map,ok] at raw
  cases answers <;> cases raw
  exact .input _

theorem transfer_reblock_step {h s u t entry it sending answers es} (stop : KernelStop h s) (mi : MachineInv s)
    (noStart : NoStarting s.external) (found : s.external.task? pid1 = some t)
    (blocked : t.phase = .blocked entry (.socket (.vsock (if sending then .send it else .receive it)))) (waiting : WaitingTransfer s.external sending it)
    (step : Engine.step P s (.resume pid1 answers) = .next u es) :
    KernelStop (h ++ [⟨s,.resume pid1 answers,u,es⟩]) u := by
  obtain ⟨_,facts⟩ := mi.procs
  have off := Procs.blocked_off_current facts.tasks found blocked
  have quiet := mi.pid1.pid1Quiet.not_pending found
  have normal : answers.head? ≠ some Answer.interrupt := by
    intro head
    obtain ⟨tail,rfl⟩ := List.head?_eq_some_iff.mp head
    rw [quiet_interruptible_resume_reject tail found blocked off quiet (show (waitOperations pid1 t entry _).interrupt = some (Socket.Vsock.resumeTransfer it sending true) by cases sending <;> rfl)] at step
    contradiction
  exact (privconst% ProvableZdr.Gate.Proof.Machine.Extra.WaitScanStep ProvableZdr.Gate.Proof.Extra.KernelStop.of_scan)
    stop noStart found blocked (.inl rfl) (transferRun found blocked off quiet mi.pid1.noKvm normal waiting) step

end ProvableZdr.Gate.Proof.Extra.KernelStop
