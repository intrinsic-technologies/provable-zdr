import ProvableZdr.Gate.Proof.Machine.Extra.WaitZombie
import ProvableZdr.Gate.Contracts.Cleanup.ReapedWait
import ProvableZdr.Gate.Proof.Files.ExitMemory
import ProvableZdr.Gate.Contracts.Sink.ChildResume
import ProvableZdr.Gate.Proof.Machine.Extra.ConnectResume
import ProvableZdr.Gate.LinuxLemmas.Close

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open ProvableZdr.Gate.Contracts.Attempt (wait_run_frame errno_ne_tid statusWord_spec)

theorem quiet_wait4_interrupt {c : Context} {t entry child addr}
    (row : c.kernel.task? pid1 = some t) (blocked : t.phase = .blocked entry (.child (.pid child) addr 0))
    (off : c.kernel.current ≠ some pid1) (quiet : t.signalPending = false) (head : c.answers.head? = some .interrupt) :
    (withDriverReleaseOnCompletion pid1 (resumeStep pid1)).run c = .error (.input .invalid) := by
  cases answers : c.answers with
  | nil => simp [answers] at head
  | cons first rest =>
    simp only [answers, List.head?_cons, Option.some.injEq] at head
    subst first
    simp [withDriverReleaseOnCompletion, resumeStep, waitOperations, row, blocked, off, quiet, answers,
      readAnswer, readIfNext, peekAnswer?, discard, Functor.mapConst, StateT.map, Function.comp_apply,
      Function.const_apply, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, StateT.run,
      Except.bind, Except.pure, throw, throwThe, MonadExceptOf.throw, StateT.lift, set, MonadStateOf.set, StateT.set]

/-- Reaping, accounting for the child, and copying the status word leave every
socket intact. The status copy can return EFAULT after the reap. -/
private theorem zombie_sockets {ctx last : Context} {caller : Task} {child : Process} {tid : Tid}
    {code : ExitStatus} {addr out} (current : ctx.kernel.currentTask? = some caller)
    (found : ctx.kernel.process? tid.toProcessId = some child)
    (parent : ctx.kernel.parentProcess? child = some caller.process) (dead : child.exitStatus = some code)
    (ran : (Wait4.resume (.pid tid) addr 0).run ctx = .ok (out,last)) :
    last.kernel.sockets = ctx.kernel.sockets := by
  unfold Wait4.resume at ran
  conv at ran => lhs; arg 1; whnf
  simp [getCurrentTask,current,found,parent,dead,selectChild,bind,StateT.bind,StateT.run,pure,
    StateT.pure,get,getThe,MonadStateOf.get,StateT.get,Except.bind,Except.pure] at ran
  repeat' first
    | contradiction
    | (cases ran; rfl)
    | split at ran
    | simp only [setKernel,modify,modifyGet,MonadStateOf.modifyGet,StateT.modifyGet,
        bind,StateT.bind,Except.bind,pure,Except.pure] at ran
  all_goals
    first | cases ran | skip
    have stored := (Files.write_user32_frame _ _ (by assumption)).sockets
    have status := (statusWord_spec (by assumption)).1
    rw [stored,status]
    rfl


/-- The successful retry parks PID 1, preserving its robust-list head, the
open descriptions, pipes and sockets. -/
def ReapedWait (k u : KernelData) (task : Task) (entry : SyscallEntry) : Prop :=
  u.openFiles = k.openFiles ∧ u.pipes = k.pipes ∧ u.sockets = k.sockets ∧
    ∃ after value, u.task? pid1 = some after ∧ after.phase = .parked (entry.complete value) ∧
      after.robustHead = task.robustHead

/-- A zombie retry propagates the inner scan's failure, or completes the
status copy (including EFAULT), parks the parent, and runs the driver sweep. -/
theorem zombie_retry_result {k : KernelData} {task entry child addr proc status} (c : Context)
    (kernel : c.kernel = k) (found : k.task? pid1 = some task)
    (blocked : task.phase = .blocked entry (.child (.pid child) addr 0)) (off : k.current ≠ some pid1)
    (normal : c.answers.head? ≠ some .interrupt) (clean : VM.NoKvm k) (small : child.val < pidMaxLimit)
    (group : k.process? child.toProcessId = some proc) (parent : proc.parentThread = some pid1)
    (dead : proc.exitStatus = some status) :
    let calling := {k with current := some pid1}.setTask pid1 {task with phase := .syscall entry}
    match (withDriverReleaseOnCompletion pid1 (resumeStep pid1)).run c with
    | .error why => (Wait4.resume (.pid child) addr 0).run {c with kernel := calling} = .error why
    | .ok (_,last) => ReapedWait k last.kernel task entry := by
  subst k
  intro calling
  let active := {c with kernel := calling}
  let caller := {task with phase := Task.Phase.syscall entry}
  have row : calling.task? pid1 = some caller := by simp [calling, caller, task?_setTask]
  have selected : calling.currentTask? = some caller := row
  have kin : calling.parentProcess? proc = some caller.process := by simp [KernelData.parentProcess?, parent, row]
  cases scan : (Wait4.resume (.pid child) addr 0).run active with
  | error stop =>
    change (Wait4.resume (.pid child) addr (0#64)) ⟨calling,c.answers,c.events,c.failedGrowths,c.cpu⟩ = _ at scan
    have fail : (resumeStep pid1).run c = .error stop := by
      simp [resumeStep, found, blocked, off, waitOperations, normal, setKernel, readIfNext, peekAnswer?,
        discard, Functor.mapConst, StateT.map, Function.comp_apply, Function.const_apply,
        get, getThe, MonadStateOf.get, StateT.get, bind, StateT.bind, StateT.run, modify, modifyGet,
        MonadStateOf.modifyGet, StateT.modifyGet, pure, StateT.pure, Except.bind, Except.pure,
        show ({c.kernel with current := some pid1}.setTask pid1 {task with phase := .syscall entry}) = calling from rfl,
        scan] <;> rw [scan] <;> rfl
    have wrapped : (withDriverReleaseOnCompletion pid1 (resumeStep pid1)).run c = .error stop := by
      unfold withDriverReleaseOnCompletion
      simp only [StateT.run_bind,StateT.run_get,pure_bind,found,fail]; rfl
    rw [wrapped]
  | ok pair =>
    obtain ⟨out,mid⟩ := pair
    have ret := Cleanup.zombie_wait_result (ctx := active) addr selected group kin dead scan
    have shape : ∃ v, out = .returns v ∧ Errno.restartCode? v = none := by
      rcases ret with rfl | rfl
      · exact ⟨_,rfl,rfl⟩
      · refine ⟨_,rfl,?_⟩
        apply List.find?_eq_none.mpr
        intro e _
        exact fun eq => errno_ne_tid small (beq_iff_eq.mp eq)
    obtain ⟨v,rfl,restart⟩ := shape
    obtain ⟨cur, files, kvm, kept | ⟨impossible, _⟩⟩ := wait_run_frame scan
    · have still := kept.2 pid1 caller row (by intro _ _ eq; cases eq)
      have current : mid.kernel.current = some pid1 := cur
      have resumed : mid.kernel.currentTask? = some caller := by simp [KernelData.currentTask?, current, still]
      let parked := {caller with phase := Task.Phase.parked (entry.complete v), restartBlock :=
        if v == Errno.ERESTART_RESTARTBLOCK.result then some (Wait.child (.pid child) addr 0).restartBlock else caller.restartBlock}
      let after := {(mid.kernel.setTask pid1 parked) with current := c.kernel.current}
      let last := {mid with kernel := after}
      change (Wait4.resume (.pid child) addr (0#64)) ⟨calling,c.answers,c.events,c.failedGrowths,c.cpu⟩ = _ at scan
      have step : (resumeStep pid1).run c = .ok (0,last) := by
        simp [liftM, MonadLiftT.monadLift, MonadLift.monadLift, StateT.lift, resumeStep, found, blocked, off, waitOperations, normal, setKernel,
          readIfNext, peekAnswer?, discard, Functor.mapConst, StateT.map, Function.comp_apply, Function.const_apply,
          setReleased_eq, KernelData.releaseOutputs_of_sockets, KernelData.releaseOutputs_self,
          Wait.releaseOrder, Wait.references, List.foldlM_nil, getCurrent, getCurrentTask, modifyCurrentTask,
          modifyKernel, get, getThe, MonadStateOf.get, StateT.get, bind, StateT.bind,
          modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, StateT.pure,
          StateT.run, Except.bind, Except.pure, pure, last, after, parked, resumed, current, caller, restart,
          show ({c.kernel with current := some pid1}.setTask pid1 {task with phase := .syscall entry}) = calling from rfl,
          scan]
        <;> rfl
      have noDrivers : VM.NoKvm after :=
        ProvableZdr.Gate.Contracts.Attempt.noKvm_of_tables clean files kvm
      have hit : last.kernel.task? pid1 = some parked := by change (mid.kernel.setTask pid1 parked).task? pid1 = _; simp [task?_setTask]
      have swept := resume_sweep_ok found step noDrivers
      rw [swept]
      exact ⟨files,(Contracts.Sink.wait_resume_step found blocked step).1,
        zombie_sockets (ctx := active) (last := mid) selected group kin dead scan,parked,v,hit,rfl,rfl⟩
    · cases impossible

/-- A normal exact-child retry propagates only errors of the inner zombie scan.
A successful status store or an EFAULT both park the caller, preserve its saved
entry through reaping and complete the zero-reference driver sweep. -/
theorem zombie_retry_body {k : KernelData} {task entry child addr proc status why} (c : Context)
    (kernel : c.kernel = k) (found : k.task? pid1 = some task)
    (blocked : task.phase = .blocked entry (.child (.pid child) addr 0)) (off : k.current ≠ some pid1)
    (normal : c.answers.head? ≠ some .interrupt) (clean : VM.NoKvm k) (small : child.val < pidMaxLimit)
    (group : k.process? child.toProcessId = some proc) (parent : proc.parentThread = some pid1)
    (dead : proc.exitStatus = some status)
    (raw : (withDriverReleaseOnCompletion pid1 (resumeStep pid1)).run c = .error why) :
    let calling := {k with current := some pid1}.setTask pid1 {task with phase := .syscall entry}
    (Wait4.resume (.pid child) addr 0).run {c with kernel := calling} = .error why := by
  have result := zombie_retry_result c kernel found blocked off normal clean small group parent dead
  dsimp only at result ⊢
  rw [raw] at result
  exact result

end ProvableZdr.Gate.Proof.Extra.KernelStop
