import ProvableZdr.Gate.Proof.Invariant.TimerAllocReply
import ProvableZdr.Gate.Proof.Machine.ProcessArch
import ProvableZdr.Gate.Proof.Machine.Support
import ProvableZdr.Gate.Proof.Machine.ChildCaseSteps
import ProvableZdr.Gate.Proof.Machine.ForkRows
import ProvableZdr.Gate.Proof.Machine.StartFields
import ProvableZdr.Gate.Proof.MachineProcsRun
import ProvableZdr.Gate.Proof.SiteCase
import ProvableZdr.Gate.Contracts.Coverage.Preservation
import ProvableZdr.Gate.Contracts.Coverage.Forward

/-! Forward machine field for seccomp policy invariants. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

namespace Fields
namespace Seccomp

theorem boot {b s} (loaded : sBoot installed gateElf b = some s) : Seccomp s := by
  intro tid task found
  have member := Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some found)
  obtain rfl : tid = Spec.Gate.pid1 := by
    simpa using (ProcessDomain.boot loaded).task tid member
  obtain ⟨_, init, _, _, filters⟩ := (boot_pid1_process loaded).1.task
  cases Option.some.inj (init.symm.trans found)
  exact filters

/-- An empty filter chain allows the pending call of any selected task. -/
theorem pending_allowed {s : KernelState} {tid : Tid} (filters : Seccomp s)
    (call : KernelData.PendingSyscall s.external tid) :
    Engine.seccompVerdict s.external call = .allow := by
  have empty := filters tid call.task (Option.get_mem call.present)
  simp [Engine.seccompVerdict, empty]

private def EmptyFilters (k : KernelData) : Prop :=
  ∀ tid t, k.task? tid = some t → t.seccompFilters = []

private theorem same_tasks {k v : KernelData} (old : EmptyFilters k) (eq : v.tasks = k.tasks) :
    EmptyFilters v := fun q t found => old q t (by simpa only [KernelData.task?, eq] using found)

private theorem set_task {k : KernelData} (old : EmptyFilters k) (tid : Tid) (task : Task)
    (empty : task.seccompFilters = []) : EmptyFilters (k.setTask tid task) := by
  intro q t found
  rw [task?_setTask] at found
  split at found
  · cases found; exact empty
  · exact old q t found

private theorem modify_task {k : KernelData} (old : EmptyFilters k) (tid : Tid) (f : Task → Task)
    (same : ∀ t, (f t).seccompFilters = t.seccompFilters) : EmptyFilters (k.modifyTask tid f) := by
  intro q t found
  rw [task?_modifyTask] at found
  split at found
  · obtain ⟨before, hit, rfl⟩ := Option.map_eq_some_iff.mp found
    exact (same before).trans (old _ _ hit)
  · exact old _ _ found

private theorem attempt {s u : KernelState} {tid} (i : StepInputs) (task : KernelData.UserExecution s.external tid)
    (ran : Attempt.run P s task i = .completed u ∨ Attempt.run P s task i = .syscall u ∨
      ∃ trap, Attempt.run P s task i = .trap trap u) : EmptyFilters s.external → EmptyFilters u.external := by
  apply Files.attempt_relation (fun k v => EmptyFilters k → EmptyFilters v) (fun a b => b ∘ a) _ _ _ i task ran
  · intro s v tsc fault step old
    obtain ⟨b, change⟩ := (ProvableZdr.Gate.FrameProofs.generatedPlatformFrame s v tsc fault step).changes
    rcases change with eq | ⟨tid, t, trap, _, found, _, eq⟩ <;> rw [eq]
    · exact old
    · exact set_task (same_tasks old rfl) _ _ (old tid t found)
  · intro k v tid trap repaired old
    unfold Attempt.repairWrite? at repaired
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at repaired
    obtain ⟨_, _, _, _, _, _, _, _, mid, copy, rfl⟩ := repaired
    exact modify_task (same_tasks old (Procs.copyFilePage_tables copy).1) _ _ (fun _ => rfl)
  · intro k v tid trap fails grown old
    obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := growStack?_eq_some grown
    exact modify_task (same_tasks old (Procs.grow_tables _ _ _ _ _ _).1) _ _ (fun _ => rfl)

private theorem group_exit {k : KernelData} (old : EmptyFilters k) (pid proc status members) :
    EmptyFilters (VM.startGroupExitMembers k pid proc status members) := by
  unfold VM.startGroupExitMembers
  apply same_tasks _ rfl
  apply List.foldlRecOn (motive := EmptyFilters)
  · exact old
  · rintro v prior ⟨tid, task⟩ _
    have keep := Procs.retarget_invariant EmptyFilters
      (fun v id h => modify_task h id _ (fun _ => rfl)) v tid task (~~~task.blockedSignals) prior
    unfold Syscalls.Exit.beginThread
    simp only [Id.run]
    split
    · exact prior
    · repeat' first | exact modify_task keep _ _ (fun _ => rfl)
                    | exact same_tasks (modify_task keep _ _ (fun _ => rfl)) rfl | split

theorem step_run {h s w u es inputs} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.run inputs) = .next u es) :
    Seccomp u := by
  rcases Files.run_relation_or_trapped (fun k v => EmptyFilters k → EmptyFilters v)
      attempt (fun caller entry prev old => set_task (prev old) _ _
        (prev old _ caller.task (Option.get_mem caller.present))) step with
    kept | ⟨tid, task, mid, trap, ref, _, _, ran, _, kept, edge⟩
  · exact kept mi.seccomp
  · obtain ⟨proc, sig, _, _, rfl⟩ := accepted_trap_groupExit mi task ran ref edge
    exact group_exit (kept mi.seccomp) _ proc _ _

private theorem empty_of_handler {k u : KernelData} (old : EmptyFilters k)
    (rows : HandlerTasks k u) : EmptyFilters u := by
  intro tid t hit
  obtain ⟨before, found, same, _⟩ := rows tid t hit
  exact same.trans (old tid before found)

/-- A call from the ordinary handler catalog keeps all filters empty through
the handler, syscall completion and any default signal delivery. -/
theorem closed_reply {s u : KernelState} {tid answers r es}
    (mi : MachineInv s) (call : KernelData.PendingSyscall s.external tid)
    (member : (Engine.syscallNumber call.entry.context).toNat ∈ closedReplyNumbers)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) : Seccomp u := by
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  obtain ⟨handled, outcome⟩ := Handlers.closed ready mi.sockets (ChildCases.callerTargets mi call)
    (ChildCases.ioctlSite mi call) member ran
  exact (ScheduleRows.complete (handled.ready ready) outcome.1 done_).filters
    (empty_of_handler mi.seccomp handled.tasks)

/-- Every pending call except exec and group exit preserves the empty filter chain. -/
theorem ordinary_reply {s u : KernelState} {tid answers r es}
    (mi : MachineInv s) (call : KernelData.PendingSyscall s.external tid)
    (ordinary : (Engine.syscallNumber call.entry.context).toNat ∉ [59, 231])
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) : Seccomp u := by
  have census : (Engine.syscallNumber call.entry.context).toNat ∈ childReplyNumbers := by
    by_cases parent : tid = pid1
    · subst tid
      obtain ⟨_, found, phase⟩ := pendingSyscall_lookup call
      obtain ⟨_, _, registers⟩ := mi.pid1Ctx.pending found phase
      exact pid1_reply_census _ registers.1.allowed
    · exact child_reply_census _ (mi.childCalls.pending_number parent call)
  rcases child_reply_census_split _ census with closed | fields | rest
  · exact closed_reply mi call closed ran done_
  · simp only [fieldReplyNumbers, List.mem_cons, List.not_mem_nil, or_false] at fields
    rcases fields with dup | socket | arch | pipe
    · rw [show Engine.syscallNumber call.entry.context = 33 from BitVec.eq_of_toNat_eq dup] at ran
      exact (Timerfd.reply_dup2_machine_fields mi ran done_).2
    · rw [show Engine.syscallNumber call.entry.context = 41 from BitVec.eq_of_toNat_eq socket] at ran
      exact (Timerfd.reply_socket_create_machine_fields mi ran done_).2
    · have nr : Engine.syscallNumber call.entry.context = 158 := BitVec.eq_of_toNat_eq arch
      have effect := ChildCases.childReplyArch mi call nr ran
      apply (ScheduleRows.complete effect.ready effect.kept done_).filters
      obtain ⟨_, was | was⟩ := ProvableZdr.Gate.Proof.Procs.arch_result mi call nr ran
      · rw [was]; exact mi.seccomp
      · rw [was]
        exact set_task mi.seccomp _ _ (mi.seccomp tid call.task (Option.get_mem call.present))
    · rw [show Engine.syscallNumber call.entry.context = 293 from BitVec.eq_of_toNat_eq pipe] at ran
      exact (Timerfd.reply_pipe_create_machine_fields mi ran done_).2
  · rcases List.mem_cons.mp rest with opened | life
    · rw [show Engine.syscallNumber call.entry.context = 2 from BitVec.eq_of_toNat_eq opened] at ran
      exact (Timerfd.reply_open_any_machine_fields mi ran done_).2
    · rcases List.mem_cons.mp life with fork | rest
      · exact (ForkRows.completed mi call (BitVec.eq_of_toNat_eq fork) ran done_).2.1
      · exact (ordinary rest).elim

private theorem exit_completed {s u : KernelState} {tid es} {r : Syscalls.Result} (mi : MachineInv s)
    (departs : Departs s.external r.kernel) (outcome : Walk.NoRestore r.outcome)
    (done_ : Engine.completeSyscall P s tid r = .next u es) : Seccomp u := by
  have ready := departs.ready (Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions)
  exact (ScheduleRows.complete ready outcome.1 done_).filters (empty_of_handler mi.seccomp departs.taskRows)

theorem step_reply {h s w u es answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reply answers) = .next u es) :
    Seccomp u := by
  rcases reply_cases mi.seccomp step with ⟨_, _, notify, _⟩ | ⟨tid, current, cases⟩
  · obtain ⟨_, facts⟩ := mi.procs
    simp [KernelData.notifyParent, facts.noNotification] at notify
  · rcases cases with ⟨call, r, pending, ran, done_⟩ | exitStage | execStage | start
    · by_cases life : (Engine.syscallNumber call.entry.context).toNat ∈ [59, 231]
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at life
        rcases life with exec | exits
        · obtain ⟨⟨fields, _, _, filters⟩, outcome⟩ :=
            ChildCases.childExecveFilesFilters inv mi call (BitVec.eq_of_toNat_eq exec) ran
          exact (ScheduleRows.complete fields.ready outcome done_).filters filters
        · obtain ⟨departs, outcome⟩ :=
            ChildCases.childExitGroupDeparts inv mi call (BitVec.eq_of_toNat_eq exits) ran
          exact exit_completed mi departs outcome done_
      · exact ordinary_reply mi call life ran done_
    · obtain ⟨task, work, r, found, phase, ran, done_⟩ := exitStage
      obtain ⟨departs, outcome⟩ := ChildCases.childExitDeparts inv mi current found phase ran
      exact exit_completed mi departs outcome done_
    · obtain ⟨task, _, found, phase, _, _⟩ := execStage
      exact (ChildCases.noExecPhase mi found phase).elim
    · obtain ⟨task, ctx, addr, r, found, phase, ran, done_⟩ := start
      exact (StartFields.completed mi found phase ran done_).filters mi.seccomp

theorem step_resume {h s w u es tid answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.resume tid answers) = .next u es) :
    Seccomp u := by
  obtain ⟨r, ran, rfl⟩ := Resume.resume_cases step
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  obtain ⟨_, _, _, _, _, _, rows⟩ :=
    Resume.resume_rows ready mi.sockets (ChildCases.reachedWaits inv mi tid) ran
  exact empty_of_handler mi.seccomp rows.tasks

theorem step_schedule {h s w u es tid} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.schedule tid) = .next u es) :
    Seccomp u := by
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  exact (ScheduleRows.schedule ready step).filters mi.seccomp

theorem step_trigger {h s w u es id answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.trigger id answers) = .next u es) :
    Seccomp u := by
  rw [VM.engine_trigger_unarmed id answers mi.timers.unarmed] at step
  contradiction

theorem step_network {h s w u es id event} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.network id event) = .next u es) :
    Seccomp u := by
  have same := congrArg LinuxUserProofs.EngineProjection.EngineSocketView.machine
    (LinuxUserProofs.EngineProjection.network_view step)
  have tasks : u.external.tasks = s.external.tasks :=
    congrArg (fun k => k.external.tasks) same
  intro tid task found
  exact mi.seccomp tid task (by simpa only [KernelData.task?, tasks] using found)

theorem step_reapExternal {h s w u es pid} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reapExternal pid) = .next u es) :
    Seccomp u := by
  obtain ⟨_, facts⟩ := mi.procs
  rw [reapExternal_rejected facts.parents mi.pid1.pid1Process] at step
  contradiction


end Seccomp
end Fields
end ProvableZdr.Gate.Proof
