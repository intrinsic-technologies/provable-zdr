import ProvableZdr.Gate.Proof.Machine.ProcessExecComplete
import ProvableZdr.Gate.Proof.Machine.ProcessExitCommit

namespace ProvableZdr.Gate.Proof.Procs.ExecCall
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls Walk Execs

private abbrev WithTables (k : KernelData) (tid : Tid) (id : FileTableId) (child : Option Tid)
    (out : Outcome) (u : KernelData) :=
  Result child out u ∧ KernelFrame.ExecDispatch k tid id out u ∧ (out = .exits → LoaderFailure child tid u)

set_option maxHeartbeats 3200000 in
private theorem execute {k : KernelData} {tid task raw entry child} (h : HandlerState child k)
    (net : OnlyVsockSockets k) (current : k.current = some tid) (found : k.task? tid = some task)
    (phase : task.phase = .syscall entry) (off : tid ≠ pid1) :
    Outcomes (fun g => g = k) (WithTables k tid task.fileTable child) (Execve.execute raw) := by
  let refreshed := k.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task))
  let cleared := k.setTask tid (LinuxLemmas.Execve.limitCleared task)
  have hL : HandlerState child cleared := h.setTask found _ rfl rfl rfl
  have h1 : HandlerState child refreshed := h.setTask found _ (by
    change rowView (Rseq.scheduleRefresh task) = _
    obtain ⟨_,flag⟩ := row_rseq h.facts.tasks found
    unfold rowView Rseq.scheduleRefresh
    simp only [flag]; cases task.rseq <;> rfl) rfl rfl
  have ret0 (v) : ∀ g, g = k → WithTables k tid task.fileTable child (.returns v) g :=
    by
    rintro _ rfl
    exact ⟨.returns v h, ⟨fun _ _ => nofun, fun _ _ => ⟨by rw [found]; rfl, rfl, rfl⟩, fun b => b⟩, nofun⟩
  have ret1 (v) : ∀ g, g = refreshed → WithTables k tid task.fileTable child (.returns v) g :=
    by
    rintro _ rfl
    exact ⟨.returns v h1, ⟨fun _ _ => nofun, fun _ _ => ⟨by simp [refreshed, task?_setTask]; rfl, rfl, rfl⟩, fun b => b.same⟩, nofun⟩
  have retL (_ : task.credentials.processLimitFlag = .possible) (v) :
      ∀ g, g = cleared → WithTables k tid task.fileTable child (.returns v) g :=
    by
    rintro _ rfl
    exact ⟨.returns v hL, ⟨fun _ _ => nofun, fun _ _ => ⟨by simp [cleared, task?_setTask] <;> rfl, rfl, rfl⟩, fun b => b.same⟩, nofun⟩
  have task0 : ∀ g, g = k → g.currentTask? = some task := by
    rintro g rfl; simp [KernelData.currentTask?, current, found]
  have current1 : ∀ g, g = refreshed → g.current = some tid := by rintro g rfl; exact current
  have leaf (work : PendingExec) : Outcomes (fun g => g = refreshed) (WithTables k tid task.fileTable child) (Execve.complete work) := by
    intro ctx last out same run
    have row : refreshed.task? tid = some (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)) := by
      simp only [refreshed, task?_setTask, ite_true]
    obtain ⟨result, effect, failure⟩ := complete_with_failure
      (task := Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)) (same ▸ h1) (by rw [same]; exact fun id sock hit => net id sock hit)
      (current1 _ same) (same ▸ row) phase off run
    exact ⟨result, effect.source (same ▸ rfl) (same ▸ rfl), failure⟩
  have peersEmpty : ((k.threadsInOrder task.process).filter (fun x => x.1 != tid)).isEmpty = true := by
    rw [ExitGroupCall.members h.facts.leaders found]; simp
  intro ctx last out start ran
  exact Outcomes.execute (T := WithTables k tid task.fileTable child) (raw := raw) current found
    peersEmpty ret0 retL ret1 leaf start ran

private theorem driver {Q : Outcome → KernelData → Prop} {op : SysM Outcome} {ctx last : Context} {o child}
    (body : ∀ {out mid}, op.run ctx = .ok (out,mid) → Result child out mid.kernel ∧ Q out mid.kernel)
    (ran : (withDriverReleaseOnReturn op).run ctx = .ok (o,last)) : Result child o last.kernel ∧ Q o last.kernel := by
  unfold withDriverReleaseOnReturn at ran
  obtain ⟨out,mid,step,tail⟩ := run_bind_ok ran
  obtain ⟨result, extra⟩ := body step
  cases result with
  | returns v h =>
    obtain ⟨task,c1,got,after⟩ := run_bind_ok (a := getCurrentTask)
      (f := fun t => Driver.releaseUnheld t.space >>= fun _ => pure (Outcome.returns v)) tail
    rw [(run_getCurrentTask got).1] at after
    obtain ⟨_,c2,sweep,finish⟩ := run_bind_ok (a := Driver.releaseUnheld task.space)
      (f := fun _ => pure (Outcome.returns v)) after
    change Kvm.releaseUnheld task.space _ = .ok (_,_) at sweep
    rw [VM.releaseUnheld_run_of_allKvmReferenced _ _ h.noKvm.allKvmReferenced] at sweep
    obtain ⟨rfl,same⟩ := Prod.mk.inj (Except.ok.inj sweep)
    rw [← same] at finish
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj finish)
    exact ⟨.returns _ h, extra⟩
  | executes ip sp h => cases tail; exact ⟨.executes _ _ h, extra⟩
  | exits facts => cases tail; exact ⟨.exits facts, extra⟩

private theorem completedResult {s u : KernelState} {tid r es child}
    (after : Result child r.outcome r.kernel) (done_ : Engine.completeSyscall P s tid r = .next u es) :
    Facts u.external child := by
  generalize outcome : r.outcome = out at after
  cases after with
  | returns v h => exact complete_returning h.facts h.empty h.ready outcome done_
  | exits facts => exact (completeSyscall_exits outcome done_).1 ▸ facts
  | executes ip sp h =>
    simp only [Engine.completeSyscall, Rseq.guardTransition, outcome] at done_
    split at done_ <;> try contradiction
    split at done_ <;> try contradiction
    split at done_ <;> try contradiction
    apply Facts.delivery (ran := done_) <;> first | exact h.facts | exact h.empty | exact h.ready

/-- The handler can return an error, stage an exit, or install the new image. -/
theorem dispatch_with_failure {s : KernelState} {tid r answers child}
    (mi : MachineInv s) (old : Facts s.external child) (c : KernelData.PendingSyscall s.external tid)
    (nr : Engine.syscallNumber c.entry.context = 59)
    (ran : Syscalls.execute s.external (Engine.syscallNumber c.entry.context)
      (Engine.syscallArguments c.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    Result child r.outcome r.kernel ∧ KernelFrame.ExecDispatch s.external tid c.task.fileTable r.outcome r.kernel ∧
      (r.outcome = .exits → LoaderFailure child tid r.kernel) := by
  obtain ⟨cur,found,ph⟩ := pendingSyscall_lookup c
  have off : tid ≠ pid1 := by
    rintro rfl
    obtain ⟨_,_,regs⟩ := mi.pid1Ctx.pending found ph
    have listed := regs.1.allowed
    rw [nr] at listed; exact absurd listed (by decide)
  rw [nr] at ran
  unfold Syscalls.execute at ran
  have which : catalog.lookup 59 = some (fun raw => growingStacks (Execve.execute raw)) := rfl
  rw [which] at ran
  obtain ⟨last,run,eq⟩ := runOutcome_ok ran
  rw [eq]
  apply driver (Q := fun out k => KernelFrame.ExecDispatch s.external tid c.task.fileTable out k ∧
    (out = .exits → LoaderFailure child tid k)) _ run
  intro out mid body
  apply retry_exit (P := fun k => HandlerState child k ∧ OnlyVsockSockets k ∧ k.current = some tid ∧
      k.task? tid = some c.task ∧ k.fileTables = s.external.fileTables ∧ k.openFiles = s.external.openFiles)
    (Q := WithTables s.external tid c.task.fileTable child) _ _ _ body
  · intro k id addr n perm kind h
    refine ⟨h.1.grow .., ?_⟩
    unfold StackGrowth.grow
    split <;> exact h.2
  · intro ctx last out h one
    obtain ⟨result, tables, failure⟩ := execute h.1 h.2.1 h.2.2.1 h.2.2.2.1 ph off rfl one
    exact ⟨result, tables.source h.2.2.2.2.1 h.2.2.2.2.2, failure⟩
  · exact ⟨.of_machine mi old, mi.sockets, cur, found, rfl, rfl⟩

theorem dispatch_descriptors {s : KernelState} {tid r answers child}
    (mi : MachineInv s) (old : Facts s.external child) (c : KernelData.PendingSyscall s.external tid)
    (nr : Engine.syscallNumber c.entry.context = 59)
    (ran : Syscalls.execute s.external (Engine.syscallNumber c.entry.context)
      (Engine.syscallArguments c.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    Result child r.outcome r.kernel ∧ KernelFrame.ExecDispatch s.external tid c.task.fileTable r.outcome r.kernel := by
  obtain ⟨result,effect,_⟩ := dispatch_with_failure mi old c nr ran
  exact ⟨result,effect⟩

theorem dispatch_tables {s : KernelState} {tid r answers child}
    (mi : MachineInv s) (old : Facts s.external child) (c : KernelData.PendingSyscall s.external tid)
    (nr : Engine.syscallNumber c.entry.context = 59)
    (ran : Syscalls.execute s.external (Engine.syscallNumber c.entry.context)
      (Engine.syscallArguments c.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    Result child r.outcome r.kernel ∧ KernelFrame.ExecEffect s.external tid c.task.fileTable r.outcome r.kernel := by
  obtain ⟨result, descriptor⟩ := dispatch_descriptors mi old c nr ran
  exact ⟨result, descriptor.installed⟩

theorem dispatchResult {s : KernelState} {tid r answers child}
    (mi : MachineInv s) (old : Facts s.external child) (c : KernelData.PendingSyscall s.external tid)
    (nr : Engine.syscallNumber c.entry.context = 59)
    (ran : Syscalls.execute s.external (Engine.syscallNumber c.entry.context)
      (Engine.syscallArguments c.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    Result child r.outcome r.kernel :=
  (dispatch_tables mi old c nr ran).1

/-- The accepted reply preserves process facts through signal delivery or group exit. -/
theorem completed {s u : KernelState} {tid r es answers child}
    (mi : MachineInv s) (old : Facts s.external child) (c : KernelData.PendingSyscall s.external tid)
    (nr : Engine.syscallNumber c.entry.context = 59)
    (ran : Syscalls.execute s.external (Engine.syscallNumber c.entry.context)
      (Engine.syscallArguments c.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) : Facts u.external child :=
  completedResult (dispatchResult mi old c nr ran) done_

end ProvableZdr.Gate.Proof.Procs.ExecCall
