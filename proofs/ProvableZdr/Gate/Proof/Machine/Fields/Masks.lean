import ProvableZdr.Gate.Proof.Machine.Support
import ProvableZdr.Gate.Proof.Machine.Fields.MasksExit
import ProvableZdr.Gate.Proof.Machine.Fields.MasksResume
import ProvableZdr.Gate.Proof.Machine.Fields.MasksReply
import ProvableZdr.Gate.Proof.Machine.ChildCaseSteps
import ProvableZdr.Gate.Proof.Machine.RunTrap
import ProvableZdr.Gate.Proof.Machine.ForkRows
import ProvableZdr.Gate.Proof.Machine.StartFields
import ProvableZdr.Gate.Proof.MachineProcsRun
import ProvableZdr.Gate.Proof.ProcFrames
import ProvableZdr.Gate.TraceProofs.GeneratedPlatformFrame

/-! Forward machine field for signal masks. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

namespace Fields
namespace Masks

theorem boot {b s} (loaded : sBoot installed gateElf b = some s) : MachineSignals.NoTaskBlocksSigkill s ∧ MachineSignals.ActiveSigkillQueuedDying s := by
  exact ProvableZdr.Gate.Proof.masks_boot loaded

/-- A trap accepted after a user instruction stages a group exit, preserving blocked masks. -/
theorem trap_unblocked {h s w u es} {inputs : StepInputs} (inv : Invariant installed h s w) (mi : MachineInv s)
    (mid : KernelState) (tid : Tid) (ref : KernelData.TaskAt mid.external tid) (trap : Trap)
    (task : KernelData.UserExecution s.external tid)
    (ran : Attempt.run P s task inputs = .trap trap mid)
    (prior : NoTaskBlocksSigkill mid)
    (edge : Engine.trapped P mid ref trap inputs.failingFrameGrowths = .next u es) :
    NoTaskBlocksSigkill u := by
  obtain ⟨proc, sig, _, _, rfl⟩ := accepted_trap_groupExit mi task ran ref edge
  exact noTaskBlocksSigkill_groupExit _ proc _ _ prior

private def InitQueueEmpty (k : KernelData) : Prop := ∀ t, k.task? pid1 = some t → t.pendingSignals = []

private theorem modify_empty {k : KernelData} (prior : InitQueueEmpty k) (tid : Tid) (f : Task → Task)
    (keep : ∀ t, t.pendingSignals = [] → (f t).pendingSignals = []) : InitQueueEmpty (k.modifyTask tid f) := by
  intro t found
  rw [task?_modifyTask] at found
  split at found
  · obtain ⟨before, row, rfl⟩ := Option.map_eq_some_iff.mp found
    apply keep
    subst tid
    exact prior _ row
  · exact prior _ found

private theorem begin_empty {k : KernelData} (old : InitQueueEmpty k) (tid task st) :
    InitQueueEmpty (Syscalls.Exit.beginThread k tid task st false) := by
  have keep := Procs.retarget_invariant InitQueueEmpty
    (fun v id h => modify_empty h id _ (fun _ eq => eq)) k tid task (~~~task.blockedSignals) old
  unfold Syscalls.Exit.beginThread
  simp only [Id.run]
  split
  · exact old
  · repeat' first | exact modify_empty keep _ _ (fun _ _ => rfl) | split

private theorem group_exit_empty {k : KernelData} (old : InitQueueEmpty k) (pid proc st members) :
    InitQueueEmpty (VM.startGroupExitMembers k pid proc st members) := by
  unfold VM.startGroupExitMembers
  change InitQueueEmpty (List.foldl _ _ members)
  apply List.foldlRecOn (motive := InitQueueEmpty)
  · exact old
  · intro v prior member _
    exact begin_empty prior member.1 member.2 _

/-- The trapping child's group is committed. The only other task is PID 1,
whose private and shared queues remain empty throughout exit staging. -/
theorem trap_active {h s w u es} {inputs : StepInputs} (inv : Invariant installed h s w) (mi : MachineInv s)
    (mid : KernelState) (tid : Tid) (ref : KernelData.TaskAt mid.external tid) (trap : Trap)
    (task : KernelData.UserExecution s.external tid) (ran : Attempt.run P s task inputs = .trap trap mid)
    (frame : SetterFrame s.external mid.external)
    (edge : Engine.trapped P mid ref trap inputs.failingFrameGrowths = .next u es) :
    ActiveSigkillQueuedDying u := by
  obtain ⟨proc, sig, present, child, rfl⟩ := accepted_trap_groupExit mi task ran ref edge
  obtain ⟨_, facts⟩ := mi.procs
  obtain ⟨_, groups, threads⟩ := Files.attempt_processes
    ProvableZdr.Gate.FrameProofs.generatedPlatformFrame inputs task (.inr (.inr ⟨trap, ran⟩))
  have identity := threads tid
  rw [show mid.external.task? tid = some ref.task from Option.get_mem ref.present,
    show s.external.task? tid = some task.task from Option.get_mem task.present] at identity
  have lead := (Option.some.inj identity).trans (facts.leaders tid task.task (Option.get_mem task.present))
  have domain := Procs.domain_of_child_group facts (id := tid)
    (fun eq => child (lead.trans (congrArg Tid.toProcessId eq)))
    (group := proc) (by simpa only [KernelData.process?, groups, lead] using present)
  let status := ExitStatus.killed sig true
  let members := mid.external.threadsInOrder ref.task.process
  let final := VM.startGroupExitMembers mid.external ref.task.process proc status members
  intro q t g found group active undecided info queued number
  change final.task? q = some t at found
  change final.process? q.toProcessId = some g at group
  have mask := groupExit_blocked_mask mid.external ref.task.process proc status members q
  change (final.task? q).map _ = _ at mask
  rw [found] at mask
  obtain ⟨before, old, _⟩ := Option.map_eq_some_iff.mp mask.symm
  have original := threads q
  rw [old] at original
  obtain ⟨source, hit, _⟩ := Option.map_eq_some_iff.mp original.symm
  rcases domain.task q (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some hit)) with rfl | eq
  · have empty : InitQueueEmpty mid.external := by
      intro p row
      have vals := frame.tasks pid1
      rw [row, hit] at vals
      exact (congrArg (fun x => x.2.2.1) (Option.some.inj vals)).trans ((mi.pid1.pid1Quiet.task _ hit).1)
    have cmp : compare ref.task.process pid1.toProcessId ≠ .eq := fun eq =>
      child ((privconst% ProvableZdr.Gate.Proof.ProcessDomain ProvableZdr.Gate.Proof.ProcessDomain.sameGroup) eq)
    have same := (startGroupExit_other mid.external ref.task.process pid1.toProcessId proc status cmp).1
    have shared := mi.pid1.pid1Quiet.group g (by
      have was := same.symm.trans group
      simpa only [KernelData.process?, groups] using was)
    have privateQueue := group_exit_empty empty ref.task.process proc status members t found
    simp [privateQueue, shared] at queued
  · cases Option.some.inj eq
    have committed := startGroupExit_commits mid.external present status members
    change (final.process? ref.task.process).bind Process.groupExit = _ at committed
    rw [lead, group] at committed
    simp [undecided] at committed

theorem step_run {h s w u es inputs} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.run inputs) = .next u es) :
    MachineSignals.NoTaskBlocksSigkill u ∧ MachineSignals.ActiveSigkillQueuedDying u := by
  have platform := ProvableZdr.Gate.FrameProofs.generatedPlatformFrame
  have attempted {a b : KernelState} {tid} (i : StepInputs) (t : KernelData.UserExecution a.external tid)
      (ran : Attempt.run P a t i = .completed b ∨ Attempt.run P a t i = .syscall b ∨
        ∃ fault, Attempt.run P a t i = .trap fault b) : SetterFrame a.external b.external := by
    have groups := (Files.attempt_processes platform i t ran).2.1
    exact ⟨fun q => (attempt_signalFrame platform.signalFrame q i t ran).symm,
      fun q => by simp only [KernelData.process?, groups]⟩
  have entered {k v : KernelData} {tid} (caller : KernelData.UserExecution v tid) (entry : SyscallEntry)
      (base : SetterFrame k v) : SetterFrame k (v.setTask tid {caller.task with phase := .syscall entry}) := by
    apply base.trans
    apply (privconst% ProvableZdr.Gate.Proof.ProcFrames ProvableZdr.Gate.Proof.set_task_from_source)
      (.refl v) (show v.task? tid = some caller.task from Option.get_mem caller.present)
    have ph : caller.task.phase = .user := Procs.user_of_isUser caller.user
    simp [taskSignalView, Task.exitWork, ph]
  rcases Files.run_relation_or_trapped SetterFrame attempted entered step with
    kept | ⟨tid, task, mid, trap, ref, _, _, ran, _, kept, edge⟩
  · exact ⟨sigkill_mask_of_signal_view mi.masks.1 kept.tasks, kept.weak.activeSigkillQueuedDying mi.masks.2⟩
  · exact ⟨trap_unblocked inv mi mid tid ref trap task ran (sigkill_mask_of_signal_view mi.masks.1 kept.tasks) edge,
      trap_active inv mi mid tid ref trap task ran kept edge⟩

/-- Open: an observed, permitted syscall reply (the census of `gateReplyNumbers`). -/
theorem reply_call_masks {h s w u es answers c} (inv : Invariant installed h s w) (mi : MachineInv s)
    (call : (Edge.mk s (.reply answers) u es).call = some c)
    (allowed : permittedCall installed ⟨s,.reply answers,u,es⟩ c)
    (step : Engine.step P s (.reply answers) = .next u es) :
    MachineSignals.NoTaskBlocksSigkill u ∧ MachineSignals.ActiveSigkillQueuedDying u := by
  by_cases fork : c.nr = 57
  · exact (ForkRows.observed mi call fork step).2.2
  · exact MaskSteps.reply inv mi call allowed fork step

/-- Open: a reply with no observed call (child start, exit work, exec completion, or the
parent notification). -/
theorem reply_nocall_masks {h s w u es answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (absent : ¬ ∃ c, (Edge.mk s (.reply answers) u es).call = some c)
    (step : Engine.step P s (.reply answers) = .next u es) :
    MachineSignals.NoTaskBlocksSigkill u ∧ MachineSignals.ActiveSigkillQueuedDying u := by
  rcases reply_cases mi.seccomp step with ⟨_, _, notify, _⟩ | ⟨tid, current, cases⟩
  · obtain ⟨_, facts⟩ := mi.procs
    simp [KernelData.notifyParent, facts.noNotification] at notify
  · rcases cases with ⟨call, r, pending, ran, done_⟩ | exitStage | execStage | start
    · exact (absent (by simp [Edge.call, current, pending])).elim
    · obtain ⟨task, work, r, found, phase, ran, done_⟩ := exitStage
      exact MaskSteps.exit_masks mi current found phase ran done_
    · obtain ⟨task, _, found, phase, _, _⟩ := execStage
      exact (ChildCases.noExecPhase mi found phase).elim
    · obtain ⟨task, ctx, addr, r, found, phase, ran, done_⟩ := start
      have kept := StartFields.completed mi found phase ran done_
      exact ⟨kept.unblocked mi.masks.1, kept.queues.queued_dying mi.masks.2⟩

theorem step_reply_of_permitted {h s w u es answers} (inv : Invariant installed h s w)
    (mi : MachineInv s)
    (permitted : ∀ c, (Edge.mk s (.reply answers) u es).call = some c →
      permittedCall installed ⟨s,.reply answers,u,es⟩ c)
    (step : Engine.step P s (.reply answers) = .next u es) :
    MachineSignals.NoTaskBlocksSigkill u ∧ MachineSignals.ActiveSigkillQueuedDying u := by
  by_cases observed : ∃ c, (Edge.mk s (.reply answers) u es).call = some c
  · obtain ⟨c, call⟩ := observed
    exact reply_call_masks inv mi call (permitted c call) step
  · exact reply_nocall_masks inv mi observed step

/-- Open: resumption of a blocked call other than `pause`. -/
theorem resume_other_masks {h s w u es tid answers} (inv : Invariant installed h s w)
    (mi : MachineInv s)
    (other : ¬ ∃ task entry, s.external.task? tid = some task ∧ task.phase = .blocked entry .pause)
    (step : Engine.step P s (.resume tid answers) = .next u es) :
    MachineSignals.NoTaskBlocksSigkill u ∧ MachineSignals.ActiveSigkillQueuedDying u := by
  exact MaskSteps.resume_masks mi step

theorem step_resume {h s w u es tid answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.resume tid answers) = .next u es) :
    MachineSignals.NoTaskBlocksSigkill u ∧ MachineSignals.ActiveSigkillQueuedDying u := by
  by_cases paused : ∃ task entry, s.external.task? tid = some task ∧ task.phase = .blocked entry .pause
  · obtain ⟨task,entry,found,phase⟩ := paused
    exact masks_pause_resume mi.masks mi.pid1.noKvm found phase step
  · exact resume_other_masks inv mi paused step

/-- A switch to a task with exit work, in a group exit, or with a signal pending, or
away from a task in `exiting` or `exec`. -/
theorem schedule_exit_masks {h s w u es tid} (inv : Invariant installed h s w) (mi : MachineInv s)
    (other : s.external.current ≠ some tid)
    (loud : ¬ ((s.external.task? tid).all (fun task => !task.signalPending) = true ∧
      LinuxUserProofs.VM.ScheduleReady s tid))
    (step : Engine.step P s (.schedule tid) = .next u es) :
    MachineSignals.NoTaskBlocksSigkill u ∧ MachineSignals.ActiveSigkillQueuedDying u := by
  have kept := ScheduleRows.schedule
    (Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions) step
  exact ⟨kept.unblocked mi.masks.1, kept.queues.queued_dying mi.masks.2⟩

theorem step_schedule {h s w u es tid} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.schedule tid) = .next u es) :
    MachineSignals.NoTaskBlocksSigkill u ∧ MachineSignals.ActiveSigkillQueuedDying u := by
  by_cases current : s.external.current = some tid
  · simp only [Engine.step, current, Option.isNone_some, Bool.false_and, Bool.false_eq_true, ite_false] at step
    cases got : s.external.taskAt? tid with
    | none => simp [Engine.schedule, got] at step
    | some target =>
      cases phase : target.task.phase <;>
        simp only [Engine.schedule, got, current, BEq.rfl, ↓reduceIte, Id.run, phase] at step <;>
        first | contradiction | (cases step; exact mi.masks)
  by_cases calm : (s.external.task? tid).all (fun task => !task.signalPending) = true ∧
      LinuxUserProofs.VM.ScheduleReady s tid
  · exact masks_quiet_schedule mi.masks calm.1 calm.2 step
  · exact schedule_exit_masks inv mi current calm step

theorem step_trigger {h s w u es id answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.trigger id answers) = .next u es) :
    MachineSignals.NoTaskBlocksSigkill u ∧ MachineSignals.ActiveSigkillQueuedDying u := by
  rw [VM.engine_trigger_unarmed id answers mi.timers.unarmed] at step
  contradiction

theorem step_network {h s w u es id event} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.network id event) = .next u es) :
    MachineSignals.NoTaskBlocksSigkill u ∧ MachineSignals.ActiveSigkillQueuedDying u := by
  exact MachineMasks.masks_step_network mi.masks step

theorem step_reapExternal {h s w u es pid} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reapExternal pid) = .next u es) :
    MachineSignals.NoTaskBlocksSigkill u ∧ MachineSignals.ActiveSigkillQueuedDying u := by
  exact MachineMasks.masks_step_reapExternal mi.masks step

end Masks
end Fields

end ProvableZdr.Gate.Proof
