import ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedFd.Packet
import ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedFd.Resources

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Syscalls


private structure SocketRows (k : KernelData) : Prop where
  caller : ∃ task table, k.currentTask? = some task ∧ k.fileTable? task.fileTable = some table
  limit : ∃ proc lim, k.currentProcess? = some proc ∧ proc.limits.limit RLIMIT_NOFILE = .known lim
  clean : VM.NoKvm k

private theorem SocketRows.modifyTable {k : KernelData} (rows : SocketRows k)
    (id : FileTableId) (f : FileTable → FileTable) : SocketRows (k.modifyFileTable id f) := by
  obtain ⟨t,tab,who,table⟩ := rows.caller
  refine ⟨⟨t,if id = t.fileTable then f tab else tab,who,?_⟩,rows.limit,⟨rows.clean.files,rows.clean.vms⟩⟩
  rw [fileTable?_modifyFileTable]
  by_cases same : id = t.fileTable
  · subst id; simp [table]
  · simp [same, Ne.symm same, table]

private theorem SocketRows.install {k : KernelData} (rows : SocketRows k)
    (table fd sockets id status flag) :
    SocketRows (({k with sockets} : KernelData).installOpenFile table fd
      {target := .socket id, offset := 0, status} flag) := by
  let base : KernelData := {k with sockets}
  let row : SocketRows base := ⟨rows.caller, rows.limit, ⟨rows.clean.files,rows.clean.vms⟩⟩
  let modified := row.modifyTable table (·.insert fd {openFileId := base.freshOpenFile, closeOnExec := flag})
  refine ⟨modified.caller, rows.limit, ⟨?_,rows.clean.vms⟩⟩
  intro key file hit driver
  rw [openFiles_installOpenFile] at hit
  split at hit
  · cases hit; intro bad; cases bad
  · exact rows.clean.files _ _ hit driver

open SafeAction

private theorem taskAction : SafeAction SocketRows getCurrentTask := by
  intro c old
  obtain ⟨t,_,h,_⟩ := old.caller
  have ran : getCurrentTask.run c = .ok (t,c) := by
    simp only [getCurrentTask,StateT.run_bind,StateT.run_get,pure_bind,h]
    rfl
  rw [ran]
  exact old

private theorem tableAction : SafeAction SocketRows getFileTable := by
  intro c old
  obtain ⟨t,tab,caller,table⟩ := old.caller
  have live : c.kernel.currentFileTable? = some tab := by simp [KernelData.currentFileTable?,caller,table]
  have ran : getFileTable.run c = .ok (tab,c) := by
    simp only [getFileTable,StateT.run_bind,StateT.run_get,pure_bind,live]
    rfl
  rw [ran]
  exact old

private theorem limitAction : SafeAction SocketRows (Syscalls.Files.resourceLimit RLIMIT_NOFILE) := by
  intro c old
  obtain ⟨p,lim,caller,limit⟩ := old.limit
  have got : getProcess.run c = .ok (p,c) := by
    simp only [getProcess,StateT.run_bind,StateT.run_get,pure_bind,caller]
    rfl
  have ran : (Syscalls.Files.resourceLimit RLIMIT_NOFILE).run c = .ok (lim,c) := by
    unfold Syscalls.Files.resourceLimit
    rw [StateT.run_bind,got]
    dsimp only [Bind.bind,Except.bind]
    rw [limit]
    rfl
  rw [ran]
  exact old

private theorem inputStop {α} (e) : SafeAction SocketRows (throw (.input e) : SysM α) :=
  fun _ _ => .input _

private theorem environmentStop {α} (r) : SafeAction SocketRows (throw (.environment r) : SysM α) :=
  fun _ _ => .environment _

private theorem discardAction {α} {op : SysM α} (first : SafeAction SocketRows op) :
    SafeAction SocketRows (discard op) := by
  intro c old
  have ok := first c old
  have eq : (discard op).run c = (op.run c >>= fun p => pure ((), p.2)) := rfl
  rw [eq]
  cases got : op.run c with
  | error why => rw [got] at ok; exact ok
  | ok p => rw [got] at ok; exact ok

private theorem getThen {β} {f : Context → SysM β}
    (more : ∀ c, SocketRows c.kernel → match (f c).run c with
      | .ok (_, last) => SocketRows last.kernel
      | .error why => Boot.QuietStop why) :
    SafeAction SocketRows (get >>= f) := by
  intro c old
  exact more c old

/-- A read of the context keeps its rows for the rest of the action. -/
private theorem getKeep {β} {g : Context → SysM β}
    (more : ∀ x, SocketRows x.kernel → SafeAction SocketRows (g x)) :
    SafeAction SocketRows (get >>= g) := by
  intro c old
  exact more c old c old

/-- The creation installs the allocated socket into a kernel read earlier by `get`. -/
private theorem setInstall {k : KernelData} (rows : SocketRows k) (table fd sockets id status flag) :
    SafeAction SocketRows (setKernel (({k with sockets} : KernelData).installOpenFile table fd
      {target := .socket id, offset := 0, status} flag)) := by
  intro c _
  first
    | exact rows.install table fd sockets id status flag
    | (simp only [StateT.run,setKernel,modify,modifyGet,modifyGetThe,MonadStateOf.modifyGet,StateT.modifyGet]
       exact rows.install table fd sockets id status flag)

private theorem errorsOrGap (errors uncovered : List Errno) (gap : String) :
    SafeAction SocketRows (readErrorAnswerOrGap? errors uncovered gap) := by
  unfold readErrorAnswerOrGap?
  apply bindOp SafeAction.answer
  intro a
  cases a <;> try dsimp only
  all_goals repeat' (try dsimp only) <;> first
    | with_reducible apply inputStop
    | with_reducible apply environmentStop
    | with_reducible apply ret
    | with_reducible apply SafeAction.getState
    | unfold noAnswerLeft
    | with_reducible refine bindOp ?_ (fun _ => ?_)
    | split

private theorem vsockCreate :
    SafeAction SocketRows (Socket.Create.sockCreate ⟨40,0x80001,0⟩) := by
  unfold Socket.Create.sockCreate
  simp (config := {decide := true}) only [Socket.Create.Arguments.baseType,ite_false,ite_true]
  repeat' (try dsimp only) <;> first
    | with_reducible apply SafeAction.errors
    | with_reducible apply SafeAction.getState
    | with_reducible apply ret
    | with_reducible apply inputStop
    | with_reducible refine bindOp ?_ (fun _ => ?_)
    | split

private theorem socketAction {raw : RawArguments} (family : raw.arg1 = 40)
    (kind : raw.arg2 = 0x80001) (proto : raw.arg3 = 0) :
    SafeAction SocketRows (Socket.Create.execute (.decode raw)) := by
  have args : Socket.Create.Arguments.decode raw = ⟨40,0x80001,0⟩ := by
    simp [Socket.Create.Arguments.decode,family,kind,proto]
  rw [args]
  unfold Socket.Create.execute
  have flags : (Socket.Create.Arguments.mk 40 0x80001 0).badFlags = false := by
    decide
  simp only [flags,Bool.false_eq_true,ite_false]
  apply bindOp vsockCreate
  intro result
  cases result <;> try exact ret _
  repeat' (try dsimp only) <;> first
    -- lean-x86: the allocation's pair `let` is already projections, so no `split`.
    | (apply getThen; intro c old; dsimp only
       simpa only [StateT.run,StateT.bind,bind,pure,Except.pure,Except.bind,setKernel,modify,modifyGet,
         modifyGetThe,MonadStateOf.modifyGet,StateT.modifyGet]
         using old.install _ _ _ _ _ _)
    | (apply getThen; intro c old; dsimp only; split
       simpa only [StateT.run,StateT.bind,bind,pure,Except.pure,Except.bind,setKernel,modify,modifyGet,
         modifyGetThe,MonadStateOf.modifyGet,StateT.modifyGet]
         using old.install _ _ _ _ _ _)
    | (apply setInstall; assumption)
    | (with_reducible apply getKeep; intro _ _)
    | with_reducible apply SafeAction.reservation
    | with_reducible apply limitAction
    | with_reducible apply tableAction
    | with_reducible apply SafeAction.getState
    | with_reducible apply taskAction
    | with_reducible apply discardAction
    | with_reducible apply errorsOrGap
    | with_reducible apply ret
    | with_reducible refine bindOp ?_ (fun _ => ?_)
    | split

theorem socketStopped_of_handler
    (safe : HandlerAt 41 (Handler.returning fun raw => Socket.Create.execute (.decode raw))) :
    Stopped 41 :=
  stopped_of_handler rfl safe

/-- A measured VSOCK stream creation has a registered family and PID 1's boot
descriptor limit. Its allocation choices either return or reject the packet. -/
theorem socketStopped : Stopped 41 := by
  apply socketStopped_of_handler
  intro h s w tid answers inv src call pending turn nr
  obtain rfl : tid = pid1 := pid1_of_reply_number src.machine turn call.selected call (by rw [nr]; decide)
  obtain ⟨cur, atTask, phase⟩ := pendingSyscall_lookup call
  have caller : s.external.currentTask? = some call.task := by simp [KernelData.currentTask?,cur,atTask]
  obtain ⟨_, facts⟩ := src.machine.procs
  obtain ⟨⟨p,group⟩, _, ⟨tab,files⟩, _⟩ := KernelFrame.task_resources facts.tasks atTask
    (by simp [Task.holdsResources,Task.exitWork,phase])
  have own := facts.leaders pid1 _ atTask
  obtain ⟨lim,limit⟩ := pid1_nofile inv src (own ▸ group)
  have rows : SocketRows s.external := ⟨⟨_,_,caller,files⟩,
    ⟨p,lim,by simp [KernelData.currentProcess?,caller,group],limit⟩,src.machine.pid1.noKvm⟩
  obtain ⟨_,_,regs,_⟩ := src.machine.pid1Ctx.pending atTask phase
  obtain ⟨family,kind,proto⟩ := regs.socket (by rw [nr]; rfl)
  let c : Context := {kernel := s.external, answers, cpu := Engine.cpuInfo P}
  let op := Socket.Create.execute (.decode (Engine.syscallArguments call.entry.context))
  have safe := socketAction family kind proto c rows
  change SafeHandlerResult ((Outcome.returns <$> op).run c)
  rw [StateT.run_map]
  cases run : op.run c with
  | error why =>
    rwa [run] at safe
  | ok pair =>
    obtain ⟨v,last⟩ := pair
    rw [run] at safe
    obtain ⟨t,_,live,_⟩ := safe.caller
    exact ⟨t,live,safe.clean⟩

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
