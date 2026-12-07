import ProvableZdr.Gate.LinuxLemmas.Close
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.SocketConnect.ConnectReply
import ProvableZdr.Gate.Proof.Machine.Extra.KernelStop
import ProvableZdr.Gate.Proof.Machine.ChildResume
import ProvableZdr.Gate.Proof.MachineProcsSleep
import ProvableZdr.Gate.Contracts.Launch.ForkInterruptResume

/-! # Boot ledger: the resume of PID 1's blocked `connect`

The normal VSOCK connect retry (`Vsock.resumeConnect`) of PID 1 either re-blocks on the same wait
or parks PID 1 at `entry.complete v`. Only the socket table may change, and it changes only when
`v` is an error. This follows the reasoning of `Machine/Extra/ConnectRetry` and `ConnectResume`
(not imported), for the case where the wait's open file stays held after the retry. -/

namespace ProvableZdr.Gate.Proof.Boot.K2c
set_option linter.unusedSimpArgs false
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open ProvableZdr.Gate.Proof.Extra (KernelStop)

theorem errno_msb (e : Errno) : e.result.msb = true := by
  have big := errno_big e
  rw [BitVec.msb_eq_decide]; simp; omega

/-- Operands of PID 1's connect retry (copy of `Extra.connectSource` for PID 1). -/
theorem retry_source {h s task entry fileId} (stop : KernelStop h s)
    (found : s.external.task? pid1 = some task)
    (blocked : task.phase = .blocked entry (.socket (.vsock (.connect fileId)))) :
    ∃ opened id sock st, s.external.openFiles.openFiles.get? fileId = some opened ∧
      opened.target = .socket id ∧ s.external.socket? id = some sock ∧
      sock.vsockState? = some st ∧
      (match st with
        | .connecting _ => True
        | .failed _ e => e = .ECONNRESET
        | .connected _ _ => True
        | _ => False) := by
  have valid := List.all_eq_true.mp stop.sockets.1 (pid1, task)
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

/-- A normal retry of a failed connection (copy of `Extra.retryFailed`). -/
theorem retry_failed {ctx : Context} {file opened id sock peer err task}
    (held : ctx.kernel.openFiles.openFiles.get? file = some opened)
    (target : opened.target = .socket id) (socket : ctx.kernel.socket? id = some sock)
    (failed : sock.protocolState = .vsock (.failed peer err))
    (row : ctx.kernel.currentTask? = some task) (quiet : task.signalPending = false) :
    (Syscalls.Socket.Vsock.resumeConnect file false).run ctx =
      .ok (.returns err.result, {ctx with kernel.sockets := (ctx.kernel.sockets.modify id
        fun s => {s with protocolState := .vsock .unconnected})}) := by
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

/-- A quiet connect retry re-blocks on the same wait, or returns `value`; then only the socket
table changes, and not at all when `value` is non-negative. -/
def ConnectedFile (k : KernelData) (file : OpenFileId) : Prop :=
  ∃ opened id sock peer stream, k.openFiles.openFiles.get? file = some opened ∧
    opened.target = .socket id ∧ k.socket? id = some sock ∧ sock.protocolState = .vsock (.connected peer stream)

inductive RetryResult (c : Context) (tid : Tid) (task : Task) (entry : SyscallEntry)
    (file : OpenFileId) : Except Stop (Outcome × Context) → Prop where
  | blocked : RetryResult c tid task entry file (.ok (.blocked,
      {c with kernel := c.kernel.setTask tid {task with phase := .blocked entry (.socket (.vsock (.connect file)))}}))
  | returned (sockets : SocketTable) (value : BitVec 64) (ordinary : Errno.restartCode? value = none)
      (same : value.msb = false → sockets = c.kernel.sockets)
      (peer : value.msb = false → ConnectedFile c.kernel file) :
      RetryResult c tid task entry file (.ok (.returns value, {c with kernel.sockets := sockets}))

private abbrev heldVsock := (privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.held)

/-- Copy of `Extra.connect_normal` with a result that keeps the socket table on success. -/
theorem retry_normal {c : Context} {tid task entry file opened id sock state}
    (fileRow : c.kernel.openFiles.openFiles.get? file = some opened) (target : opened.target = .socket id)
    (socket : c.kernel.socket? id = some sock) (protocol : sock.protocolState = .vsock state)
    (allowed : match state with
      | .connecting _ => True
      | .failed _ e => e = .ECONNRESET
      | .connected _ _ => True
      | _ => False)
    (current : c.kernel.current = some tid) (row : c.kernel.currentTask? = some task)
    (call : task.phase = .syscall entry) (quiet : task.signalPending = false) :
    RetryResult c tid task entry file ((Socket.Vsock.resumeConnect file false).run c) := by
  have held : (heldVsock file).run c = .ok ((id,sock,state),c) := by
    change ((do let (i,sk) ← Socket.heldSocket file
                let .vsock state := sk.protocolState
                pure (i,sk,state)) : SysM _).run c = _
    simp only [Socket.heldSocket, StateT.run_bind, StateT.run_get, pure_bind, fileRow, target,
      OpenTarget.testSocket, socket, StateT.run_pure, protocol]
    rfl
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
    exact RetryResult.returned c.kernel.sockets 0 rfl (fun _ => rfl)
      (fun _ => ⟨opened, id, sock, peer, stream, fileRow, target, socket, protocol⟩)
  | failed peer err =>
    have reset : err = .ECONNRESET := allowed
    subst reset
    rw [retry_failed fileRow target socket protocol row quiet]
    exact RetryResult.returned _ _ rfl (fun m => absurd (errno_msb _) (by rw [m]; decide))
        (fun m => absurd (errno_msb _) (by rw [m]; decide))
  | connecting peer =>
    unfold Socket.Vsock.resumeConnect
    rw [StateT.run_bind, held]
    simp [StateT.run, getCurrentTask, quiet, row, getSyscallEntry, block, modifyCurrentTask,
      current, getCurrent, call, modifyKernel, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
      StateT.pure, pure, Except.bind, Except.pure]
    exact .blocked

/-- The kernel a connect retry step leaves. -/
inductive StepEnd (k : KernelData) (tid : Tid) (t : Task) (entry : SyscallEntry)
    (file : OpenFileId) : KernelData → Prop where
  | blocked : StepEnd k tid t entry file
      ((k.setTask tid {t with phase := .syscall entry}).setTask tid
        {t with phase := .blocked entry (.socket (.vsock (.connect file)))})
  | returned (S : SocketTable) (value : BitVec 64) (restart : Option Wait)
      (same : value.msb = false → S = k.sockets)
      (peer : value.msb = false → ConnectedFile k file) :
      StepEnd k tid t entry file
        { ((k.setTask tid {t with phase := .syscall entry}).setTask tid
            {t with phase := .parked (entry.complete value), restartBlock := restart}) with sockets := S }

private theorem statePure_apply {α : Type} (a : α) (c : Context) :
    (StateT.pure a c : Except Stop (α × Context)) = .ok (a, c) := rfl

theorem retry_step_result {c : Context} {tid t entry file opened id sock state}
    (row : c.kernel.task? tid = some t) (blocked : t.phase = .blocked entry (.socket (.vsock (.connect file))))
    (off : c.kernel.current ≠ some tid) (normal : c.answers.head? ≠ some Answer.interrupt)
    (quiet : t.signalPending = false) (clean : VM.NoKvm c.kernel)
    (heldK : ∀ k : KernelData, k.fileTables = c.kernel.fileTables → k.openFileHeld file = true)
    (fileRow : c.kernel.openFiles.openFiles.get? file = some opened) (target : opened.target = .socket id)
    (socket : c.kernel.socket? id = some sock) (protocol : sock.protocolState = .vsock state)
    (allowed : match state with
      | .connecting _ => True
      | .failed _ e => e = .ECONNRESET
      | .connected _ _ => True
      | _ => False) :
    ∃ last, (resumeStep tid).run c = .ok (0,last) ∧ VM.NoKvm last.kernel ∧ last.answers = c.answers ∧
      last.events = c.events ∧ StepEnd c.kernel tid t entry file last.kernel := by
  let wait := Wait.socket (.vsock (.connect file))
  have op : (waitOperations tid t entry (.socket (.vsock (.connect file)))).resume =
      .asCurrent (Socket.Vsock.resumeConnect file false) := rfl
  have intr : (waitOperations tid t entry (.socket (.vsock (.connect file)))).interrupt =
      some (Socket.Vsock.resumeConnect file true) := rfl
  have refuses : (waitOperations tid t entry (.socket (.vsock (.connect file)))).refusesBlockedWhileSignalPending =
      true := rfl
  have away : (c.kernel.current == some tid) = false := beq_eq_false_iff_ne.mpr off
  have order : ∀ k : KernelData, k.fileTables = c.kernel.fileTables →
      (Wait.socket (.vsock (.connect file))).releaseOrder k.openFileHeld = [] := by
    intro k tables
    simp only [Wait.releaseOrder,Wait.references,SocketWait.references,List.filter_cons,heldK k tables,
      Bool.not_true,Bool.false_eq_true,↓reduceIte,List.filter_nil]
  let caller := {t with phase := Task.Phase.syscall entry}
  let calling := {c.kernel with current := some tid}.setTask tid caller
  let active := {c with kernel := calling}
  have cur : calling.currentTask? = some caller := by
    change calling.task? tid = _
    simp [calling, task?_setTask]
  have action := retry_normal (c := active) fileRow target socket protocol allowed
    (show active.kernel.current = some tid from rfl) cur (show caller.phase = .syscall entry from rfl) quiet
  generalize actionEq : (Socket.Vsock.resumeConnect file false).run active = result at action
  cases action with
  | returned tab value ordinary same peer =>
    have plain : value ≠ Errno.ERESTART_RESTARTBLOCK.result := by
      rintro rfl; exact absurd ordinary (by decide)
    let mid := {active with kernel.sockets := tab}
    let parked := {caller with phase := Task.Phase.parked (entry.complete value)}
    let after := {mid.kernel.setTask tid parked with current := c.kernel.current}
    have safe : VM.NoKvm after := ⟨clean.files, clean.vms⟩
    let last := {mid with kernel := after, events := mid.events ++ []}
    refine ⟨last, ?_, safe, rfl, by simp [last, mid, active], .returned tab value t.restartBlock same peer⟩
    have atMid : mid.kernel.currentTask? = some caller := cur
    have now : mid.kernel.current = some tid := rfl
    -- lean-x86: the resume step folds `releaseOpenFileChecked` over the release order,
    -- which is empty while the wait holds the file.
    have fold : List.foldlM (fun current file => current.releaseOpenFileChecked file)
        {mid.kernel.setTask tid parked with current := c.kernel.current}
        ((Wait.socket (.vsock (.connect file))).releaseOrder
          ({mid.kernel.setTask tid parked with current := c.kernel.current} : KernelData).openFileHeld) =
        .ok after := by
      rw [order {mid.kernel.setTask tid parked with current := c.kernel.current} rfl]
      rfl
    have outputs : KernelData.releaseOutputs (mid.kernel.setTask tid parked) after = [] :=
      KernelData.releaseOutputs_of_sockets rfl
    change (Socket.Vsock.resumeConnect file false) ⟨calling,c.answers,c.events,c.failedGrowths,c.cpu⟩ =
      .ok (.returns value,mid) at actionEq
    simp [resumeStep, row, blocked, away, op, intr, refuses, readIfNext, peekAnswer?, normal,
      setKernel, setReleased_eq, getCurrent, getCurrentTask, modifyCurrentTask, modifyKernel,
      get, getThe, MonadStateOf.get, StateT.get, bind, StateT.bind, modify, modifyGet,
      MonadStateOf.modifyGet, StateT.modifyGet, pure, StateT.pure, StateT.run, Except.bind, Except.pure,
      liftM, MonadLiftT.monadLift, MonadLift.monadLift, StateT.lift, statePure_apply,
      show ({c.kernel with current := some tid}.setTask tid {t with phase := .syscall entry}) = calling from rfl,
      actionEq, atMid, now, ordinary, plain, order, KernelData.releaseOutputs_of_sockets, caller, parked,
      fold, outputs, last]
  | blocked =>
    let again := calling.setTask tid {caller with phase := .blocked entry wait}
    let mid := {active with kernel := again}
    let after := {again with current := c.kernel.current}
    have seen : mid.kernel.currentTask? = some {caller with phase := .blocked entry wait} := by
      change again.task? tid = _
      simp [again, task?_setTask]
    have safe : VM.NoKvm after := ⟨clean.files, clean.vms⟩
    -- The resume step folds the release over `mid.kernel` (definitionally `again`).
    have fold : List.foldlM (fun current file => current.releaseOpenFileChecked file)
        {mid.kernel with current := c.kernel.current}
        ((Wait.socket (.vsock (.connect file))).releaseOrder
          ({mid.kernel with current := c.kernel.current} : KernelData).openFileHeld) = .ok after := by
      rw [order {mid.kernel with current := c.kernel.current} rfl]
      rfl
    have outputs' : KernelData.releaseOutputs mid.kernel after = [] := KernelData.releaseOutputs_of_sockets rfl
    let last := {mid with kernel := after, events := mid.events ++ []}
    refine ⟨last, ?_, safe, rfl, by simp [last, mid, active], .blocked⟩
    change (Socket.Vsock.resumeConnect file false) ⟨calling,c.answers,c.events,c.failedGrowths,c.cpu⟩ =
      .ok (.blocked,mid) at actionEq
    simp [resumeStep, row, blocked, away, op, intr, refuses, readIfNext, peekAnswer?, normal,
      setKernel, setReleased_eq, getCurrentTask, quiet, get, getThe, MonadStateOf.get, StateT.get,
      bind, StateT.bind, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure, StateT.pure,
      StateT.run, Except.bind, Except.pure, liftM, MonadLiftT.monadLift, MonadLift.monadLift, StateT.lift,
      statePure_apply,
      show ({c.kernel with current := some tid}.setTask tid {t with phase := .syscall entry}) = calling from rfl,
      actionEq, seen, order, KernelData.releaseOutputs_of_sockets, fold, outputs', last]

/-- The optional driver sweep after a successful step (copy of `Extra.resume_sweep_ok`). -/
theorem resume_sweep {c last : Context} {tid t value}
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

private theorem next_of_ite' {c : Prop} [Decidable c] {x : Step.Result} {u : KernelState}
    {es : List Event} (h : (if c then Step.Result.reject else x) = .next u es) : x = .next u es := by
  split at h
  · contradiction
  · exact h

/-- An accepted resume ran `Syscalls.resume`, installed its kernel and emitted its events. -/
theorem resume_cases' {s u : KernelState} {tid : Tid} {answers es}
    (step : Engine.step P s (.resume tid answers) = .next u es) :
    ∃ result, Syscalls.run s.external answers (Syscalls.resume tid) (Engine.cpuInfo P) =
      .ok result ∧ u = {s with external := result.kernel} ∧ es = result.events := by
  simp only [Engine.step] at step
  split at step
  · contradiction
  have step := next_of_ite' step
  have step := next_of_ite' step
  cases ran : Syscalls.run s.external answers (Syscalls.resume tid) (Engine.cpuInfo P) with
  | error stop =>
    rw [ran] at step
    cases stop <;> contradiction
  | ok result =>
    rw [ran] at step
    simp only [Rseq.guardTransition] at step
    split at step
    · cases step
      exact ⟨result, rfl, rfl, rfl⟩
    · contradiction

/-- The resume of PID 1's blocked connect, when the wait's open file stays held by a
descriptor table: no events, and the kernel is one of the two retry ends. -/
theorem connect_resume_end {h s u t entry file answers es} (stop : KernelStop h s) (mi : MachineInv s)
    (found : s.external.task? pid1 = some t)
    (blocked : t.phase = .blocked entry (.socket (.vsock (.connect file))))
    (heldK : ∀ k : KernelData, k.fileTables = s.external.fileTables → k.openFileHeld file = true)
    (accepted : Engine.step P s (.resume pid1 answers) = .next u es) :
    es = [] ∧ StepEnd s.external pid1 t entry file u.external := by
  obtain ⟨_,facts⟩ := mi.procs
  have off := Procs.blocked_off_current facts.tasks found blocked
  have quiet := mi.pid1.pid1Quiet.not_pending found
  have normal : answers.head? ≠ some Answer.interrupt := by
    intro head
    obtain ⟨rest,rfl⟩ := List.head?_eq_some_iff.mp head
    rw [quiet_interruptible_resume_reject rest found blocked off quiet (by rfl)] at accepted
    contradiction
  obtain ⟨opened,id,sock,state,fileRow,target,socket,vsock,allowed⟩ := retry_source stop found blocked
  have protocol : sock.protocolState = .vsock state := by
    unfold LinuxUser.Socket.vsockState? at vsock
    split at vsock <;> cases vsock <;> assumption
  let c : Context := ⟨s.external,answers,[],none,Engine.cpuInfo P⟩
  let before := {c with failedGrowths := some []}
  obtain ⟨last,body,clean,unconsumed,evs,fin⟩ := retry_step_result (c := before) found blocked off normal
    quiet mi.pid1.noKvm heldK fileRow target socket protocol (by cases state <;> exact allowed)
  have wrapped := resume_sweep (c := before) found body clean
  have grow := VM.growingStacks_run_ok (withDriverReleaseOnCompletion pid1 (resumeStep pid1)) c last 0 wrapped
  obtain ⟨r,raw,rfl,rfl⟩ := resume_cases' accepted
  change Syscalls.run _ _ (growingStacks (withDriverReleaseOnCompletion pid1 (resumeStep pid1))) _ = _ at raw
  simp only [Syscalls.run,runOutcome,StateT.run_map] at raw
  unfold c at grow
  rw [grow] at raw
  dsimp only [bind,Except.bind,Functor.map,Except.map] at raw
  change last.answers = answers at unconsumed
  cases answers with
  | nil =>
    simp [unconsumed, pure, Except.pure] at raw
    subst raw
    exact ⟨evs, fin⟩
  | cons choice rest => simp [unconsumed] at raw

theorem stepEnd_cases {k : KernelData} {tid t entry file K} (fin : StepEnd k tid t entry file K) :
    K = (k.setTask tid {t with phase := .syscall entry}).setTask tid
        {t with phase := .blocked entry (.socket (.vsock (.connect file)))} ∨
      ∃ S value restart, (value.msb = false → S = k.sockets) ∧ (value.msb = false → ConnectedFile k file) ∧
        K = { ((k.setTask tid {t with phase := .syscall entry}).setTask tid
            {t with phase := .parked (entry.complete value), restartBlock := restart}) with sockets := S } := by
  cases fin with
  | blocked => exact .inl rfl
  | returned S value restart same peer => exact .inr ⟨S, value, restart, same, peer, rfl⟩

/-- What the retry leaves: the NSM log, the other tasks, PID 1's descriptors, and PID 1 either
blocked on the same wait with the sockets kept, or parked at `entry.complete value`. -/
theorem stepEnd_view {s u : KernelState} {t entry file}
    (row : s.external.task? pid1 = some t) (fin : StepEnd s.external pid1 t entry file u.external) :
    u.external.drivers.nsmRequests = s.external.drivers.nsmRequests ∧
      (∀ x, x ≠ pid1 → u.external.task? x = s.external.task? x) ∧
      (∀ n, descriptorFile? u pid1 n = descriptorFile? s pid1 n) ∧
      ((u.external.task? pid1 = some {t with phase := .blocked entry (.socket (.vsock (.connect file)))} ∧
          u.external.sockets = s.external.sockets) ∨
        ∃ value restart, u.external.task? pid1 =
            some {t with phase := .parked (entry.complete value), restartBlock := restart} ∧
          (value.msb = false → u.external.sockets = s.external.sockets) ∧
          (value.msb = false → ConnectedFile s.external file)) := by
  rcases stepEnd_cases fin with hK | ⟨S, value, restart, same, peer, hK⟩
  · have found : u.external.task? pid1 =
        some {t with phase := .blocked entry (.socket (.vsock (.connect file)))} := by
      rw [hK]; simp [task?_setTask]
    refine ⟨by rw [hK]; rfl, fun x ne => ?_, fds_eq row found rfl (by rw [hK]; rfl) (by rw [hK]; rfl),
      .inl ⟨found, by rw [hK]; rfl⟩⟩
    rw [hK]; simp [task?_setTask, Ne.symm ne]
  · have found : u.external.task? pid1 =
        some {t with phase := .parked (entry.complete value), restartBlock := restart} := by
      rw [hK]
      change ((s.external.setTask pid1 _).setTask pid1 _).task? pid1 = _
      simp [task?_setTask]
    refine ⟨by rw [hK]; rfl, fun x ne => ?_, fds_eq row found rfl (by rw [hK]; rfl) (by rw [hK]; rfl),
      .inr ⟨value, restart, found, (fun m => by rw [hK]; exact same m), peer⟩⟩
    rw [hK]
    change ((s.external.setTask pid1 _).setTask pid1 _).task? x = _
    simp [task?_setTask, Ne.symm ne]

end ProvableZdr.Gate.Proof.Boot.K2c
