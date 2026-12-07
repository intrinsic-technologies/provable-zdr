import ProvableZdr.Gate.Proof.Sub.ChildExec.ImageParts
import ProvableZdr.Gate.Proof.Machine.EngineOccupied
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Reply
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Resume
import ProvableZdr.Gate.Proof.Machine.KernelFrame.DescriptorHandler
import ProvableZdr.Gate.Proof.Files.CloseHistory
import ProvableZdr.Gate.Proof.Files.OpenTables
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

/-!
# Exit is terminal: `ExitFrame`

A task with exit work keeps exit work or departs, across every accepted edge. The proof
uses the "live after, live before" direction of existing frames:
* `run`, `schedule`, syscall completion and clone start: the active queues of
  `ScheduleRows.Kept` (`TaskQueue`);
* `resume`: the retry rows (`DescriptorRetryRows.live`); the resumed task was blocked;
* an exit stage: `Departs` (`TaskDeparts` keeps an exiting phase);
* a syscall handler: an exiting task is not the caller, so the caller is PID 1
  (`ProcessDomain`). PID 1's numbers are covered by `DescriptorOps.alive`, by
  unchanged task tables (`open`, `close`, `socket`, `pipe2`), or by the lone PID-1
  domain at a pending `fork`.
-/

namespace ProvableZdr.Gate.Proof.Sub.ChildExec.ExitFrames
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- A task that is live (has no exit work) after a kernel change was live before it. -/
def LiveFrom (k u : KernelData) (tid : Tid) : Prop :=
  ∀ t, u.task? tid = some t → t.exitWork = none →
    ∃ old, k.task? tid = some old ∧ old.exitWork = none

namespace LiveFrom

theorem trans {a b c : KernelData} {tid} (ab : LiveFrom a b tid) (bc : LiveFrom b c tid) :
    LiveFrom a c tid := by
  intro t found live
  obtain ⟨mid, was, alive⟩ := bc t found live
  exact ab mid was alive

theorem of_tasks {k u : KernelData} {tid} (tasks : u.tasks = k.tasks) : LiveFrom k u tid :=
  fun t found live => ⟨t, by simpa only [KernelData.task?, tasks] using found, live⟩

theorem of_queues {k u : KernelData} {tid} (queues : ScheduleRows.ActiveQueues k u) :
    LiveFrom k u tid := by
  intro t found live
  obtain ⟨b, was, queue⟩ := queues.tasks tid t found
  exact ⟨b, was, (queue live).1⟩

theorem of_ops {k u : KernelData} {tid} (ops : KernelFrame.DescriptorOps k u) : LiveFrom k u tid :=
  fun t found live => ops.alive tid t found live

theorem of_departs {k u : KernelData} {tid} (departs : Departs k u) : LiveFrom k u tid := by
  intro t found live
  obtain ⟨old, was, fields⟩ := departs.tasks tid t found
  refine ⟨old, was, ?_⟩
  cases ph : old.phase with
  | exiting w =>
    obtain ⟨next, exits⟩ := fields.2.2.2.2.2.2.1 w ph
    simp [Task.exitWork, exits] at live
  | _ => simp [Task.exitWork, ph]

end LiveFrom

theorem exiting_of_exitWork {t : Task} {w} (work : t.exitWork = some w) : t.phase = .exiting w := by
  cases ph : t.phase <;> simp [Task.exitWork, ph] at work ⊢
  exact work

/-- `ExitingKept` from the live frame of the edge. -/
theorem exitingKept_of_live {e : Edge} {tid} (live : LiveFrom e.before.external e.after.external tid) :
    ImageParts.ExitingKept e tid := by
  intro old work prior phase t found
  cases hw : t.exitWork with
  | some w => exact ⟨w, exiting_of_exitWork hw⟩
  | none =>
    obtain ⟨old', was, alive⟩ := live t found hw
    cases Option.some.inj (prior.symm.trans was)
    simp [Task.exitWork, phase] at alive

/-! ## Decisions other than `reply` -/

theorem live_run {s u i es} (mi : MachineInv s) (step : Engine.step P s (.run i) = .next u es) {tid} :
    LiveFrom s.external u.external tid :=
  .of_queues ((privconst% ProvableZdr.Gate.Proof.Machine.EngineOccupied
    ProvableZdr.Gate.Proof.EngineOccupied.runQueues) mi step)

theorem live_schedule {s u t es} (mi : MachineInv s) (step : Engine.step P s (.schedule t) = .next u es)
    {tid} : LiveFrom s.external u.external tid :=
  .of_queues (ScheduleRows.schedule (ready_of_mi mi) step).queues

theorem live_resume {s u r answers es} (mi : MachineInv s)
    (step : Engine.step P s (.resume r answers) = .next u es) {tid} :
    LiveFrom s.external u.external tid := by
  obtain ⟨result, ran, rfl⟩ := Resume.resume_cases step
  obtain ⟨_, facts⟩ := mi.procs
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  obtain ⟨_, last, body, finish⟩ := Resume.run_value ran
  obtain ⟨_, _, actor, _, _, _, _, found, blocked, _, _, _⟩ :=
    Resume.resume_trace_full ready mi.sockets (facts.waits r) ran
  obtain ⟨_, _, _, _, rows⟩ := Fields.PeerPages.Retry.growing_descriptors
    mi.peerPages ready mi.pid1.noKvm mi.sockets (facts.waits r) body
  intro t now live
  change result.kernel.task? tid = some t at now
  by_cases same : tid = r
  · subst same
    exact ⟨actor, found, by simp [Task.exitWork, blocked]⟩
  · rw [finish] at now
    exact rows.live tid t same now live

/-! ## `reply` -/

/-- `socket` and `pipe2` keep the task table. -/
theorem device_tasks {nr : BitVec 64} {a : Syscalls.RawArguments} {k u : KernelData}
    (member : nr.toNat ∈ [41, 293]) (device : KernelFrame.Device nr a k u) : u.tasks = k.tasks := by
  obtain ⟨before, after_, grows, body, quiet⟩ := device
  have early := grows.quiet.tasks
  rw [quiet.tasks]
  suffices mid : after_.tasks = before.tasks from mid.trans early
  generalize hn : nr = n at body member
  cases body with
  | dup => simp at member
  | arch => simp at member
  | socket socketed =>
    rcases socketed with steady | ⟨mid, caller, fd, file, sockets, steady, _, rfl⟩
    · exact steady.tasks
    · exact steady.tasks
  | pipe piped =>
    rcases piped with quiet | ⟨mid, caller, fd1, fd2, f1, f2, pipes, q, _, rfl⟩
    · exact quiet.tasks
    · exact q.tasks

private theorem pid1_live {s : KernelState} (mi : MachineInv s) {t : Task}
    (found : s.external.task? pid1 = some t) : t.exitWork = none := by
  obtain ⟨init, initAt, _, alive, _⟩ := mi.pid1.pid1Process.task
  cases Option.some.inj (found.symm.trans initAt)
  exact alive

theorem live_reply {h s w u es answers tid old work} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reply answers) = .next u es) (prior : s.external.task? tid = some old)
    (phase : old.phase = .exiting work) : LiveFrom s.external u.external tid := by
  have tidNe : tid ≠ pid1 := by
    rintro rfl
    have := pid1_live mi prior
    simp [Task.exitWork, phase] at this
  cases KernelFrame.reply mi step with
  | @syscall caller call r pending ran done_ allowed kept ready noRestore init common fork openRows
      ordinaryStorage devices metadata writerSettings stored timers exec exitGroup after =>
    refine LiveFrom.trans ?_ (.of_queues after.rows.queues)
    obtain ⟨_, callerAt, callerPhase⟩ := pendingSyscall_lookup call
    have notTid : caller ≠ tid := by
      rintro rfl
      cases Option.some.inj (callerAt.symm.trans prior)
      rw [phase] at callerPhase
      cases callerPhase
    obtain ⟨index, facts⟩ := mi.procs
    have dom {id : Tid} {task : Task} (ne : id ≠ pid1) (atTask : s.external.task? id = some task) :
        some id = index :=
      (facts.domain.task id (Std.TreeMap.mem_iff_isSome_getElem?.mpr
        (Option.isSome_of_eq_some atTask))).resolve_left ne
    have isInit : caller = pid1 := by
      apply Classical.byContradiction
      intro off
      exact notTid (Option.some.inj ((dom off callerAt).trans (dom tidNe prior).symm))
    subst isInit
    obtain ⟨_, _, regs⟩ := mi.pid1Ctx.pending callerAt callerPhase
    have member := regs.1.allowed
    have cases : (Engine.syscallNumber call.entry.context).toNat ∈ KernelFrame.descriptorMemoryCalls ∨
        (Engine.syscallNumber call.entry.context).toNat ∈ [0,1,19,20] ∨
        (Engine.syscallNumber call.entry.context).toNat ∈ [8,9,42,61,62,230] ∨
        (Engine.syscallNumber call.entry.context).toNat ∈ [41,293] ∨
        (Engine.syscallNumber call.entry.context).toNat = 2 ∨
        (Engine.syscallNumber call.entry.context).toNat = 3 ∨
        (Engine.syscallNumber call.entry.context).toNat = 57 := by
      revert member
      generalize (Engine.syscallNumber call.entry.context).toNat = n
      intro member
      simp only [KernelFrame.descriptorMemoryCalls, List.mem_cons, List.not_mem_nil, or_false] at member ⊢
      omega
    rcases cases with n | n | n | n | n | n | n
    · exact .of_ops (KernelFrame.descriptor_memory mi call n ran)
    · exact .of_ops (KernelFrame.descriptor_transfer mi call n ran)
    · exact .of_ops (KernelFrame.descriptor_process_calls inv mi call n ran)
    · have field : (Engine.syscallNumber call.entry.context).toNat ∈ fieldReplyNumbers := by
        simp only [fieldReplyNumbers, List.mem_cons, List.not_mem_nil, or_false] at n ⊢
        omega
      exact .of_tasks (device_tasks n (devices field))
    · rw [show Engine.syscallNumber call.entry.context = 2 from BitVec.eq_of_toNat_eq n] at ran
      exact .of_tasks (Files.open_dispatch_process_tables ran).1
    · rw [show Engine.syscallNumber call.entry.context = 3 from BitVec.eq_of_toNat_eq n] at ran
      exact .of_tasks (Files.close_dispatch_tables mi.sockets ran).2.1
    · have solo := facts.fork call pending (BitVec.eq_of_toNat_eq n)
      rcases solo.task tid (Std.TreeMap.mem_iff_isSome_getElem?.mpr
          (Option.isSome_of_eq_some prior)) with root | bad
      · exact (tidNe root).elim
      · cases bad
  | @exit caller task' work' r current found phase' ran done_ stage release notify stored timers
      outcome after =>
    exact (LiveFrom.of_departs stage).trans (.of_queues after.rows.queues)
  | @start caller task' ctx addr r current found phase' ran done_ stores noStore started tasks groups
      stored timers rows =>
    exact .of_queues rows.queues

/-! ## The part -/

/-- Exit is terminal at every accepted edge. -/
theorem exitFrame : ImageParts.ExitFrame := by
  intro h s w d u es tid inv mi _ step
  intro old work prior phase
  have live : LiveFrom s.external u.external tid := by
    cases d with
    | run i => exact live_run mi step
    | schedule t => exact live_schedule mi step
    | network id event => exact .of_tasks (network_child_tables step).1
    | trigger id answers => exact (ImageParts.trigger_rejected mi step).elim
    | externalPipeEnd _ => external_pipe_end
    | reapExternal pid => exact (ImageParts.reap_rejected mi step).elim
    | resume r answers => exact live_resume mi step
    | reply answers => exact live_reply inv mi step prior phase
  exact exitingKept_of_live (e := ⟨s, d, u, es⟩) live old work prior phase

end ProvableZdr.Gate.Proof.Sub.ChildExec.ExitFrames
