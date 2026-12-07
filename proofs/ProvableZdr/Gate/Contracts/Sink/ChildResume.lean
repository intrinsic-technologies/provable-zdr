import ProvableZdr.Gate.Contracts.Sink.WaitHandler
import ProvableZdr.Gate.LinuxLemmas.Close

namespace ProvableZdr.Gate.Contracts.Sink
open LinuxUser LinuxUser.Syscalls ProvableZdr.Spec.Gate

/-- Once a PID wait runs, resumeStep restores the old scheduler selection and
releases the empty list of references held by this wait. -/
private def restoreSelection (old : Option Tid) : SysM (BitVec 64) := do
  let current := (← get).kernel
  setReleased {current with current := old}
  return 0

private theorem restore_tables (k : KernelData) (old : Option Tid) :
    KeepsTables k (restoreSelection old) := by
  unfold restoreSelection
  apply KeepsTables.get; intro ctx same
  apply KeepsTables.bind (a := setReleased _)
  · rintro _ _ _ _ ⟨⟩
    exact same
  · intro; apply KeepsTables.ret

private def saveWaitReturn (old : Option Tid) (t : Task) (entry : SyscallEntry) (wait : Wait)
    (value : BitVec 64) : SysM (BitVec 64) := do
  let phase := match Errno.restartCode? value with
    | some code => Task.Phase.interrupted entry code
    | none => Task.Phase.parked (entry.complete value)
  if (phase matches .interrupted _ _) && !t.signalPending then
    throw (.invariant "a resumed call returns a restart code with no signal pending")
  modifyCurrentTask fun task => {task with
    phase := phase
    restartBlock := if value == Errno.ERESTART_RESTARTBLOCK.result then some wait.restartBlock else task.restartBlock}
  restoreSelection old

private theorem failed_bind {α β : Type} (fault : Stop) (next : α → SysM β) :
    StateT.bind (throw fault : SysM α) next = (throw fault : SysM β) := rfl

private theorem save_tables (k : KernelData) (old : Option Tid) (t : Task) (entry : SyscallEntry)
    (wait : Wait) (value : BitVec 64) :
    KeepsTables k (saveWaitReturn old t entry wait value) := by
  unfold saveWaitReturn
  cases restart : Errno.restartCode? value <;> cases pending : t.signalPending <;> simp <;>
    first | apply KeepsTables.stop_bind | (apply KeepsTables.bind (KeepsTables.current_task k _); intro; apply restore_tables)

private def saveBlocked (old : Option Tid) (t : Task) : SysM (BitVec 64) := do
  let .blocked _ _ := (← getCurrentTask).phase
    | throw (.invariant "a resumed call blocks but its task is not blocked")
  if t.signalPending then throw (.input .invalid)
  restoreSelection old

private theorem blocked_tables (k : KernelData) (old : Option Tid) (t : Task) :
    KeepsTables k (saveBlocked old t) := by
  unfold saveBlocked
  apply KeepsTables.bind (KeepsTables.read_task k)
  intro src
  cases src.phase <;> dsimp only <;> try apply KeepsTables.stop
  split <;> first | apply KeepsTables.stop_bind | apply restore_tables

private theorem child_noninterrupt {tid : Tid} {ctx last : Context} {t : Task} {entry : SyscallEntry}
    (target : WaitTarget) (addr usage : BitVec 64)
    (found : ctx.kernel.task? tid = some t) (blocked : t.phase = .blocked entry (.child target addr usage))
    (idle : ctx.kernel.current ≠ some tid) (normal : ctx.answers.head? ≠ some Answer.interrupt)
    {n} (accepted : (resumeStep tid).run ctx = .ok (n,last)) :
    pipeTables last.kernel = pipeTables ctx.kernel := by
  let waiting := ({ctx.kernel with current := some tid}.setTask tid {t with phase := .syscall entry})
  let start := {ctx with kernel := waiting}
  cases hr : (Wait4.resume target addr usage).run start with
  | error stop =>
    change Wait4.resume target addr usage {ctx with kernel := waiting} = _ at hr
    simp [resumeStep, found, blocked, idle, normal, waitOperations, setKernel, readIfNext, peekAnswer?, discard, Functor.mapConst, StateT.map, Function.comp_apply, Function.const_apply,
      pure, StateT.pure, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
      modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, StateT.run, Except.bind, Except.pure,
      hr, show ({ctx.kernel with current := some tid}.setTask tid {t with phase := .syscall entry}) = waiting from rfl] at accepted
  | ok pair =>
    obtain ⟨out, after⟩ := pair
    have before := wait_resume_tables ctx.kernel target addr usage start out after (by rfl) hr
    change Wait4.resume target addr usage {ctx with kernel := waiting} = _ at hr
    simp [resumeStep, found, blocked, idle, normal, waitOperations, setKernel, readIfNext, peekAnswer?, discard, Functor.mapConst, StateT.map, Function.comp_apply, Function.const_apply,
      pure, StateT.pure, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
      modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, StateT.run, Except.bind, Except.pure,
      hr, show ({ctx.kernel with current := some tid}.setTask tid {t with phase := .syscall entry}) = waiting from rfl] at accepted
    cases out with
    | returns value =>
      apply save_tables ctx.kernel ctx.kernel.current t entry (.child target addr usage) value after n last before
      cases restart : Errno.restartCode? value <;> cases pending : t.signalPending <;>
        simpa [saveWaitReturn, restart, pending, restoreSelection, bind, StateT.bind, get, getThe,
          MonadStateOf.get, StateT.get, pure, StateT.pure, StateT.run, Except.bind, Except.pure,
          Wait.releaseOrder, Wait.references, List.foldlM_nil, List.filter_nil, failed_bind, throw, throwThe,
          MonadExceptOf.throw, StateT.lift] using accepted
    | blocked =>
      apply blocked_tables ctx.kernel ctx.kernel.current t after n last before
      cases lookup : getCurrentTask after with
      | error fault =>
        simpa [saveBlocked, restoreSelection, bind, StateT.bind, get, getThe, MonadStateOf.get,
        StateT.get, pure, StateT.pure, StateT.run, Except.bind, Except.pure, Wait.releaseOrder,
        Wait.references, List.foldlM_nil, List.filter_nil, failed_bind, lookup] using accepted
      | ok pair =>
        obtain ⟨src,mid⟩ := pair
        cases phase : src.phase <;> cases pending : t.signalPending <;> simpa [saveBlocked, pending, restoreSelection, bind, StateT.bind, get, getThe, MonadStateOf.get,
        StateT.get, pure, StateT.pure, StateT.run, Except.bind, Except.pure, Wait.releaseOrder,
        Wait.references, List.foldlM_nil, List.filter_nil, failed_bind, throw, throwThe, MonadExceptOf.throw, StateT.lift, lookup, phase] using accepted
    | restores | executes | exits => cases accepted

private theorem interrupted_child {tid : Tid} (k : KernelData) (answers : List Answer) (t : Task) (entry : SyscallEntry) (target : WaitTarget) (addr usage : BitVec 64)
    (found : k.task? tid = some t) (blocked : t.phase = .blocked entry (.child target addr usage))
    (idle : k.current ≠ some tid) (signal : t.signalPending = true)
    (ctx : Context) (kc : ctx.kernel = k) (ans : ctx.answers = .interrupt :: answers)
    {n last} (ok : (resumeStep tid).run ctx = .ok (n,last)) :
    last.kernel.pipes = k.pipes ∧ last.kernel.openFiles = k.openFiles := by
  have restart : Errno.restartCode? Errno.ERESTARTSYS.result = some .ERESTARTSYS := by decide
  simp [resumeStep, found, blocked, kc, ans, idle, signal,
    waitOperations, readIfNext, peekAnswer?, discard, Functor.mapConst, StateT.map, Function.comp_apply, Function.const_apply,
    setKernel, getCurrentTask,
    getCurrent, KernelData.currentTask?, LinuxUserProofs.task?_setTask, modifyCurrentTask,
    modifyKernel, restart, setReleased_eq, KernelData.releaseOutputs_of_sockets, Wait.releaseOrder,
    Wait.references, List.foldlM_nil, List.filter_nil, pure, StateT.pure, bind, StateT.bind, get, getThe,
    MonadStateOf.get, StateT.get, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
    StateT.run, Except.bind, Except.pure, readAnswer, set, MonadStateOf.set, StateT.set] at ok
  obtain ⟨rfl, rfl⟩ := ok
  exact ⟨rfl,rfl⟩

theorem wait_resume_step {tid : Tid} {ctx last : Context} {t : Task} {entry : SyscallEntry} {target : WaitTarget} {addr usage : BitVec 64}
    {value} (found : ctx.kernel.task? tid = some t) (blocked : t.phase = .blocked entry (.child target addr usage))
    (accepted : (resumeStep tid).run ctx = .ok (value,last)) :
    last.kernel.pipes = ctx.kernel.pipes ∧ last.kernel.openFiles = ctx.kernel.openFiles := by
  by_cases current : ctx.kernel.current = some tid
  · simp [resumeStep, found, blocked, current, pure, bind, StateT.bind, get, getThe,
      MonadStateOf.get, StateT.get, throw, throwThe, MonadExceptOf.throw, StateT.lift,
      StateT.run, Except.bind, Except.pure] at accepted
  by_cases interrupt : ctx.answers.head? = some .interrupt
  · obtain ⟨rest, packet⟩ := List.head?_eq_some_iff.mp interrupt
    by_cases signal : t.signalPending = true
    · exact interrupted_child _ _ _ _ _ _ _ found blocked current signal ctx rfl packet accepted
    · simp [resumeStep, found, blocked, current, waitOperations, packet, signal, readAnswer, readIfNext, peekAnswer?, discard, Functor.mapConst, StateT.map, Function.comp_apply, Function.const_apply,
        pure, StateT.pure, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, throw,
        throwThe, MonadExceptOf.throw, StateT.lift, StateT.run, Except.bind,
        Except.pure, set, MonadStateOf.set, StateT.set] at accepted
  · exact Prod.mk.inj (child_noninterrupt target addr usage found blocked current interrupt accepted)

end ProvableZdr.Gate.Contracts.Sink
