import LinuxUserProofs.Process.ProfileControls
import LinuxUserProofs.VM.Reply
import ProvableZdr.Gate.TraceProofs.ProjectionDecisions

namespace ProvableZdr.Gate.FrameProofs
open ProvableZdr.Spec ProvableZdr.Spec.Gate
open LinuxUser LinuxUser.Machine LinuxUserProofs LinuxUserProofs.Generated
open LinuxUserProofs.TwoProcessFrame LinuxUserProofs.EngineProjection

/-- What the incoming engine observes when its saved user context is
restored. PID 1 may already be blocked at this decision. -/
structure ParkedRestore (s u : KernelState) (tid : Tid) (task : Task)
    (saved : ThreadContext) (events : List Event) : Prop where
  silent : events = []
  active : u.external.task? tid = some {task with phase := .user}
  tables : u.external = {s.external with tasks := u.external.tasks, current := some tid}
  installed : u = {saved.installUser s with external := u.external}

theorem ParkedRestore.of_idle {j u tid task ctx es}
    (idle : j.external.current = none) (atTask : j.external.task? tid = some task)
    (parked : task.phase = .parked ctx) (quiet : task.signalPending = false)
    (unnotified : task.rseqNotify = false) (live : (j.external.process? task.process).bind (·.groupExit) = none)
    (step : Engine.step P j (.schedule tid) = .next u es) : ParkedRestore j u tid task ctx es := by
  obtain ⟨silent,rfl⟩ := schedule_idle_parked idle atTask parked quiet unnotified live step
  exact ⟨silent,by simp [KernelData.setTask,KernelData.task?,Std.TreeMap.get?_eq_getElem?],rfl,rfl⟩

/-- A quiet, parked target returns directly to user mode on every
accepted schedule. An outgoing task may be parked, or may already have
entered the kernel. Its registers and rseq state belong to that task. -/
theorem ParkedRestore.of_schedule {j u tid task ctx es}
    (other : j.external.current ≠ some tid) (found : j.external.task? tid = some task)
    (parked : task.phase = .parked ctx) (quiet : task.signalPending = false)
    (unnotified : task.rseqNotify = false) (live : (j.external.process? task.process).bind (·.groupExit) = none)
    (step : Engine.step P j (.schedule tid) = .next u es) : ParkedRestore j u tid task ctx es := by
  cases current : j.external.current with
  | none => exact .of_idle current found parked quiet unnotified live step
  | some peer =>
    by_cases same : peer = tid
    · exact (other (current.trans (congrArg some same))).elim
    obtain ⟨ref,atTarget,target⟩ := taskAt?_of_task? found
    let restored (k : KernelData) : KernelState :=
      let active := ({k with current := some tid} : KernelData).setTask tid {task with phase := .user}
      {ctx.installUser j with external := active}
    have finish (k : KernelData) (tables : k = {j.external with tasks := k.tasks})
        (done_ : Engine.deliverSignals P (restored k) tid [] none = .next u es) :
        ParkedRestore j u tid task ctx es := by
      have active : (restored k).external.task? tid = some {task with phase := .user} := by
        simp [restored,task?_setTask]
      have clear : ({task with phase := .user} : Task).signalPending = false := quiet
      have delivered : Engine.deliverSignals P (restored k) tid [] none = .next (restored k) [] :=
        VM.deliverSignals_quiet (by simp only [active,Option.all_some,clear]; rfl) (by simp [active,unnotified]) [] none
      obtain ⟨state,log⟩ := Step.Result.next.inj (done_.symm.trans delivered)
      subst u
      refine ⟨log,active,?_,rfl⟩
      exact congrArg (fun base : KernelData => {base with tasks := (restored k).external.tasks, current := some tid}) tables
    have sched : Engine.schedule P j tid = .next u es := by simpa [Engine.step,current] using step
    have noWork : task.exitWork = none := by simp [Task.exitWork,parked]
    have diff : (some peer == some tid) = false := by simpa using same
    simp only [Engine.schedule,Id.run,atTarget,target,current,diff,parked,noWork,live] at sched
    cases row : j.external.task? peer with
    | none => simp [row] at sched
    | some out =>
      simp only [row] at sched
      cases phase : out.phase <;>
        simp only [phase,bind,pure] at sched
      all_goals first | contradiction | exact finish j.external rfl sched | skip
      all_goals
        repeat' first
          | exact finish (j.external.setTask peer {Rseq.scheduleRefresh out with phase := .parked (ThreadContext.capture j)}) rfl sched
          | contradiction
          | split at sched

theorem ParkedRestore.entry {j u s tid incoming saved es left right reads facts}
    (back : ParkedRestore j u tid incoming saved es)
    (same : saved = ThreadContext.capture s) (ring : s.CPL = 3) (template : ThreadContext)
    (controls : HostControls template j s)
    (ext : ChildExternal tid left right facts u.external s.external)
    (nip : reads.nip = true → saved.RIP = s.Next_IP)
    (cr2 : reads.cr2 = true → j.CR2 = s.CR2)
    (event : reads.user = true → j.Current_Event = .No_Event)
    (ce : j.Concurrent_Exception.valid = true → j.Concurrent_Exception.vector = s.Concurrent_Exception.vector) :
    ProfileEntry tid left right reads facts u s := by
  have equal := congrArg (fun c : X86.State Unit => norm (saved.installUser c)) controls
  have restored : norm (attemptState (saved.installUser s) []) = norm (attemptState s []) := by
    simp only [same,ThreadContext.installUser,VM.install_capture,← ring]
    rfl
  refine ⟨⟨?_,ext,fun h => (congrArg (fun m : KernelState => m.Next_IP) back.installed).trans (nip h),
    fun h => (congrArg (fun m : KernelState => m.CR2) back.installed).trans (cr2 h),?_,?_⟩,by rw [back.active]; rfl⟩
  · exact (congrArg (fun m : KernelState => norm (attemptState m [])) back.installed).trans
      (equal.trans restored)
  · intro valid
    have v := congrArg (fun m : KernelState => m.Concurrent_Exception.valid) back.installed
    exact (congrArg (fun m : KernelState => m.Concurrent_Exception.vector) back.installed).trans
      (ce (v.symm.trans valid))
  · intro h
    exact ⟨congrArg (fun m : KernelState => m.CPL) back.installed,
      (congrArg (fun m : KernelState => m.Current_Event) back.installed).trans (event h)⟩

end ProvableZdr.Gate.FrameProofs
