import ProvableZdr.Gate.Proof.Machine.ChildCaseSteps
import ProvableZdr.Gate.Proof.Machine.Support
import ProvableZdr.Gate.Proof.Machine.ForkRows
import ProvableZdr.Gate.Proof.Machine.StartFields
import ProvableZdr.Gate.Proof.Invariant.TimerAllocReply
import ProvableZdr.Gate.Proof.SiteCase
import ProvableZdr.Gate.Contracts.Coverage.Preservation
import ProvableZdr.Gate.Contracts.Coverage.Forward

/-! Forward machine field for default signal actions. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

namespace Fields
namespace DefaultActions

theorem boot {b s} (loaded : sBoot installed gateElf b = some s) : Files.defaultActions s.external := by
  exact Files.boot_default_actions loaded

private theorem of_processes {k v : KernelData} (old : Files.defaultActions k)
    (same : v.processes = k.processes) : Files.defaultActions v :=
  fun pid p row => old pid p (by simpa only [KernelData.process?, same] using row)

private theorem modify_group {k : KernelData} (old : Files.defaultActions k) (pid : ProcessId)
    (f : Process → Process) (same : ∀ p, (f p).signalActions = p.signalActions) :
    Files.defaultActions (k.modifyProcess pid f) :=
  (privconst% ProvableZdr.Gate.Proof.Files.SignalActions ProvableZdr.Gate.Proof.Files.change_actions)
    old pid f same

private theorem begin_thread {k : KernelData} (old : Files.defaultActions k) (tid task st) :
    Files.defaultActions (Syscalls.Exit.beginThread k tid task st false) := by
  have table := congrArg Prod.fst
    ((privconst% ProvableZdr.Gate.Proof.ProcFrames ProvableZdr.Gate.Proof.retarget_processView)
      k tid task (~~~task.blockedSignals))
  unfold Syscalls.Exit.beginThread
  simp only [Id.run]
  split
  · exact old
  · repeat' first | exact of_processes old table | exact modify_group (of_processes old table) _ _ (fun _ => rfl) | split

private theorem group_exit {k : KernelData} (old : Files.defaultActions k)
    (pid proc status members) :
    Files.defaultActions (VM.startGroupExitMembers k pid proc status members) := by
  unfold VM.startGroupExitMembers
  apply of_processes _ rfl
  apply List.foldlRecOn (motive := Files.defaultActions)
  · exact modify_group (of_processes old rfl) _ _ (fun _ => rfl)
  · intro v ok member _
    exact begin_thread ok member.1 member.2 _

theorem step_run {h s w u es inputs} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.run inputs) = .next u es) :
    Files.defaultActions u.external := by
  let platform := ProvableZdr.Gate.FrameProofs.generatedPlatformFrame
  rcases Files.run_relation_or_trapped (fun k v => v.processes = k.processes)
      (fun i t ran => (Files.attempt_processes platform i t ran).2.1)
      (fun _ _ same => same) step with
    same | ⟨tid, task, mid, trap, ref, _, _, ran, _, same, edge⟩
  · exact of_processes mi.defaultActions same
  · obtain ⟨proc, sig, _, _, rfl⟩ := accepted_trap_groupExit mi task ran ref edge
    exact group_exit (of_processes mi.defaultActions same) _ proc _ _

/-- The measured pending calls except for fork, exec and exit, including the
descriptor allocators and driver release on return. -/
theorem ordinary_reply {s u : KernelState} {tid answers r es}
    (mi : MachineInv s) (call : KernelData.PendingSyscall s.external tid)
    (other : (Engine.syscallNumber call.entry.context).toNat ∉ [57, 59, 231])
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (step : Engine.completeSyscall P s tid r = .next u es) : Files.defaultActions u.external := by
  have census : (Engine.syscallNumber call.entry.context).toNat ∈ childReplyNumbers := by
    by_cases parent : tid = pid1
    · subst tid
      obtain ⟨_, found, phase⟩ := pendingSyscall_lookup call
      obtain ⟨_, _, registers⟩ := mi.pid1Ctx.pending found phase
      exact pid1_reply_census _ registers.1.allowed
    · exact child_reply_census _ (mi.childCalls.pending_number parent call)
  rcases child_reply_census_split _ census with closed | fields | rest
  · have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
    obtain ⟨handled, plain⟩ := Handlers.closed ready mi.sockets (ChildCases.callerTargets mi call)
      (ChildCases.ioctlSite mi call) closed ran
    have next := handled.ready ready
    exact (ScheduleRows.complete next (by first | exact plain.1 | exact plain) step).actions next.actions
  · simp only [fieldReplyNumbers, List.mem_cons, List.not_mem_nil, or_false] at fields
    rcases fields with dup | socket | arch | pipe
    · rw [show Engine.syscallNumber call.entry.context = 33 from BitVec.eq_of_toNat_eq dup] at ran
      exact (Timerfd.reply_dup2_fields mi ran step).2
    · rw [show Engine.syscallNumber call.entry.context = 41 from BitVec.eq_of_toNat_eq socket] at ran
      exact (Timerfd.reply_socket_create_fields mi ran step).2
    · have effect := ChildCases.childReplyArch mi call (BitVec.eq_of_toNat_eq arch) ran
      exact (ScheduleRows.complete effect.ready effect.kept step).actions effect.ready.actions
    · rw [show Engine.syscallNumber call.entry.context = 293 from BitVec.eq_of_toNat_eq pipe] at ran
      exact (Timerfd.reply_pipe_create_fields mi ran step).2
  · rcases List.mem_cons.mp rest with opened | life
    · rw [show Engine.syscallNumber call.entry.context = 2 from BitVec.eq_of_toNat_eq opened] at ran
      exact (Timerfd.reply_open_any_fields mi ran step).2
    · exact (other life).elim

theorem pending_except_exec_exit {s u : KernelState} {tid answers r es}
    (mi : MachineInv s) (call : KernelData.PendingSyscall s.external tid)
    (other : (Engine.syscallNumber call.entry.context).toNat ∉ [59, 231])
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (step : Engine.completeSyscall P s tid r = .next u es) : Files.defaultActions u.external := by
  by_cases fork : (Engine.syscallNumber call.entry.context).toNat = 57
  · exact (ForkRows.completed mi call (BitVec.eq_of_toNat_eq fork) ran step).1
  · exact ordinary_reply mi call (fun h => (List.mem_cons.mp h).elim fork other) ran step

theorem step_reply {h s w u es answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reply answers) = .next u es) :
    Files.defaultActions u.external := by
  rcases reply_cases mi.seccomp step with ⟨_, next, notify, _⟩ | ⟨tid, current, cases⟩
  · obtain ⟨_, facts⟩ := mi.procs
    simp [KernelData.notifyParent, facts.noNotification] at notify
  · rcases cases with ⟨call, r, pending, ran, done_⟩ | exitStage | execStage | start
    · by_cases life : (Engine.syscallNumber call.entry.context).toNat ∈ [59, 231]
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at life
        rcases life with exec | exits
        · obtain ⟨⟨fields, _, _⟩, noRestore⟩ := ChildCases.childExecveFiles inv mi call
            (BitVec.eq_of_toNat_eq exec) ran
          exact (ScheduleRows.complete fields.ready noRestore done_).actions fields.ready.actions
        · obtain ⟨departs, quiet⟩ := ChildCases.childExitGroupDeparts inv mi call
            (BitVec.eq_of_toNat_eq exits) ran
          have ready := departs.ready (Files.DeliveryReady.of_process mi.pid1.pid1Process
            mi.defaultActions)
          exact (ScheduleRows.complete ready quiet.1 done_).actions ready.actions
      · exact pending_except_exec_exit mi call life ran done_
    · obtain ⟨task, work, r, found, phase, ran, done_⟩ := exitStage
      have effect := ChildCases.childReplyExit inv mi current found phase ran
      exact (ScheduleRows.complete effect.ready effect.kept done_).actions effect.ready.actions
    · obtain ⟨task, r, found, phase, ran, done_⟩ := execStage
      have effect := ChildCases.childReplyExec inv mi current found phase ran
      exact (ScheduleRows.complete effect.ready effect.kept done_).actions effect.ready.actions
    · obtain ⟨task, ctx, address, r, found, phase, ran, done_⟩ := start
      exact (StartFields.completed mi found phase ran done_).actions mi.defaultActions

theorem step_resume {h s w u es tid answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.resume tid answers) = .next u es) :
    Files.defaultActions u.external :=
  (ChildCases.resumedFieldsFiles inv mi step).1.ready.actions

theorem step_schedule {h s w u es tid} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.schedule tid) = .next u es) :
    Files.defaultActions u.external := by
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  exact (ScheduleRows.schedule ready step).actions mi.defaultActions

theorem step_trigger {h s w u es id answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.trigger id answers) = .next u es) :
    Files.defaultActions u.external := by
  rw [VM.engine_trigger_unarmed id answers mi.timers.unarmed] at step
  contradiction

theorem step_network {h s w u es id event} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.network id event) = .next u es) :
    Files.defaultActions u.external := by
  have same := congrArg LinuxUserProofs.EngineProjection.EngineSocketView.machine
    (LinuxUserProofs.EngineProjection.network_view step)
  have groups : u.external.processes = s.external.processes :=
    congrArg (fun k => k.external.processes) same
  intro pid p found sig
  apply mi.defaultActions pid p
    (by simpa only [KernelData.process?, groups] using found) sig

theorem step_reapExternal {h s w u es pid} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reapExternal pid) = .next u es) :
    Files.defaultActions u.external := by
  obtain ⟨_, facts⟩ := mi.procs
  rw [reapExternal_rejected facts.parents mi.pid1.pid1Process] at step
  contradiction

end DefaultActions
end Fields

end ProvableZdr.Gate.Proof
