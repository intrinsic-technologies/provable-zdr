import ProvableZdr.Gate.Proof.Sub.KfSigkill.KillEdges
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ReplyCurrentBase

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay
open Spec Spec.Gate LinuxUser LinuxUserProofs KfSigkill

/-- Exit work on a child leader has a committed status. The commitment survives
later calls to stage an exit with a different requested status. -/
def ChildExitCommitments (k : KernelData) : Prop :=
  ∀ ⦃tid : Tid⦄ ⦃work : Task.ExitWork⦄, tid ≠ pid1 → (k.task? tid).bind Task.exitWork = some work →
    groupExitOf k tid = some work.status

namespace ChildExitCommitments

theorem boot {b s} (loaded : sBoot installed gateElf b = some s) : ChildExitCommitments s.external := by
  intro tid work child hit
  obtain ⟨t, found, _⟩ := Option.bind_eq_some_iff.mp hit
  exact (child ((ProcessDomain.boot loaded).onlyTask tid t found)).elim

theorem frame {k u} (old : ChildExitCommitments k)
    (works : ∀ tid, (u.task? tid).bind Task.exitWork = (k.task? tid).bind Task.exitWork)
    (groups : ∀ tid, groupExitOf u tid = groupExitOf k tid) : ChildExitCommitments u := by
  intro tid work child hit
  rw [groups]
  exact old child ((works tid).symm.trans hit)

theorem setter {k u} (old : ChildExitCommitments k) (kept : SetterFrame k u) : ChildExitCommitments u := by
  apply old.frame _ (groupExitOf_of_setter kept)
  intro tid
  have eq := congrArg (fun obs => obs.bind fun v => v.2.1) (kept.tasks tid)
  simpa only [Option.bind_map, Function.comp_def, taskSignalView] using eq

theorem stage {k : KernelData} (old : ChildExitCommitments k) (leaders : Procs.TaskLeaders k)
    {pid proc} (found : k.process? pid = some proc) (status : ExitStatus) :
    ChildExitCommitments (VM.startGroupExitMembers k pid proc status (k.threadsInOrder pid)) := by
  intro tid work child hit
  by_cases target : pid = tid.toProcessId
  · subst pid
    have commit := startGroupExit_commits k found status (k.threadsInOrder tid.toProcessId)
    rw [groupExitOf,commit]
    rcases startGroupExit_work_origin k tid.toProcessId proc status _ tid hit with was | fresh
    · have prior := old child was
      simp only [groupExitOf,found,Option.bind_some] at prior
      rw [prior]
      rfl
    · exact congrArg some fresh.symm
  · have kept := staged_row_any leaders target proc status
    rw [kept.task] at hit
    simpa only [groupExitOf,kept.group] using old child hit

theorem run {s u i es} (old : ChildExitCommitments s.external) (mi : MachineInv s)
    (step : Engine.step P s (.run i) = .next u es) : ChildExitCommitments u.external := by
  let platform := ProvableZdr.Gate.FrameProofs.generatedPlatformFrame
  obtain kept | ⟨owner, task, mid, trap, ref, _, _, ran, _, kept, edge⟩ :=
    Files.run_relation_or_trapped SetterFrame
      (fun i caller ran =>
        ⟨fun q => (attempt_signalFrame platform.signalFrame q i caller ran).symm,
         fun q => by simp only [KernelData.process?, (Files.attempt_processes platform i caller ran).2.1]⟩)
      (fun {k v tid} caller entry prior => by
        have found : v.task? tid = some caller.task := Option.get_mem caller.present
        have ph : caller.task.phase = .user := Procs.user_of_isUser caller.user
        refine prior.trans (setter_setTask (.refl v) found ?_)
        simp [taskSignalView, Task.exitWork, ph]) step
  · exact old.setter kept
  · obtain ⟨proc, sig, found, _, rfl⟩ := accepted_trap_groupExit mi task ran ref edge
    obtain ⟨_, facts⟩ := mi.procs
    exact (old.setter kept).stage (leaders_of_setter kept facts.leaders) found _

private theorem leaders_of_processes {k u : KernelData} (leaders : Procs.TaskLeaders k)
    (processes : ∀ tid, (u.task? tid).map Task.process = (k.task? tid).map Task.process) :
    Procs.TaskLeaders u := by
  intro tid t found
  have same := processes tid
  rw [found,Option.map_some] at same
  obtain ⟨prev, was, proc⟩ := Option.map_eq_some_iff.mp same.symm
  exact proc.symm.trans (leaders tid prev was)

theorem scan {k u} (steps : KernelFrame.Scan k u) (old : ChildExitCommitments k)
    (leaders : Procs.TaskLeaders k) : ChildExitCommitments u ∧ Procs.TaskLeaders u := by
  induction steps with
  | refl => exact ⟨old,leaders⟩
  | clearWake k id =>
    refine ⟨old.frame (fun tid => ?_) (fun _ => rfl), leaders_of_processes leaders (fun tid => ?_)⟩
    all_goals rw [task?_modifyTask]; split <;> first | rfl | (subst tid; cases k.task? id <;> rfl)
  | dequeue _ row info =>
    have views := (dequeue_views row info).2.1
    refine ⟨old.frame (fun tid => ?_) (dequeue_groupExit info), leaders_of_processes leaders (fun tid => ?_)⟩
    · have eq := congrArg (fun obs => obs.bind Prod.snd) (views tid)
      simpa only [Files.dequeueSignal, dequeueSignal, Option.bind_map, Function.comp_def] using eq
    · have eq := congrArg (Option.map Prod.fst) (views tid)
      simpa only [Files.dequeueSignal, dequeueSignal, Option.map_map, Function.comp_def] using eq
  | @fatal s u pid status es out ready ran =>
    obtain ⟨proc,found,_,eq⟩ := KernelFrame.fatal_group ready ran
    rw [eq]
    refine ⟨old.stage leaders found _, leaders_of_processes leaders (fun tid => ?_)⟩
    have same := congrArg (Option.map Prod.fst) ((ScheduleRows.group_exit s.external pid proc status (s.external.threadsInOrder pid)).tasks tid)
    simpa only [ScheduleRows.taskRow, Option.map_map, Function.comp_def] using same
  | trans _ _ ih jh =>
    obtain ⟨mid,rows⟩ := ih old leaders
    exact jh mid rows

theorem schedule {s u t es} (old : ChildExitCommitments s.external) (mi : MachineInv s)
    (step : Engine.step P s (.schedule t) = .next u es) : ChildExitCommitments u.external := by
  obtain ⟨_,facts⟩ := mi.procs
  cases schedule_step_end mi.pid1.pid1Process step with
  | switched kept => exact old.setter kept
  | @killed mid next _ pid proc status _ kept parent found committed ran tasks groups =>
    by_cases init : pid = .namespaceInit
    · subst pid
      exact ((privconst% ProvableZdr.Gate.Proof.Files.CreateRun ProvableZdr.Gate.Proof.Files.fatal_init)
        parent.rootNamespace ran).elim
    obtain ⟨staged,_⟩ := child_fatal_step parent init found status [] false ran
    have nextRows : ChildExitCommitments next.external := by
      rw [staged]
      exact (old.setter kept).stage (leaders_of_setter kept facts.leaders) found status
    exact nextRows.setter (.of_tables tasks groups)
  | delivered kept parent groups found _ _ ran =>
    have ready := Files.DeliveryReady.of_process parent fun q p hit =>
      mi.defaultActions q p (by simpa only [KernelData.process?,groups] using hit)
    obtain ⟨v,events,steps,refresh⟩ := KernelFrame.delivery_end ready ran
    obtain ⟨_,eq,finish⟩ := onUserReturn_setter refresh
    cases eq
    exact ((scan steps (old.setter kept) (leaders_of_setter kept facts.leaders)).1).setter finish

end ChildExitCommitments

end ProvableZdr.Gate.Proof.Extra.EngineReplay
