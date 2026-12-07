import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SoloTrapFiles
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SoloModes
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SoloNotify
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SoloStage
import ProvableZdr.Gate.Proof.Files.MetadataEngine
import ProvableZdr.Gate.TraceProofs.GeneratedRun
import ProvableZdr.Gate.TraceProofs.PrefixReplies
import ProvableZdr.Gate.Proof.Machine.ChildReply
import ProvableZdr.Gate.Proof.MachineProcsRun
import ProvableZdr.Gate.Proof.Machine.RunTrap
import LinuxUserProofs.VM.Launch
import LinuxUserProofs.VM.Timer
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs

/-- The standalone kernel starts with a single thread and its live process.
Keeping the zombie status explicit also covers external reaping decisions. -/
structure SoloOwners (tid : Tid) (k : KernelData) : Prop where
  owner : ∀ id t, k.task? id = some t → id = tid ∧ t.process = tid.toProcessId
  group : ∀ t, k.task? tid = some t → ∃ p, k.process? tid.toProcessId = some p ∧ p.exitStatus = none

theorem SoloOwners.atLaunch {loaded tid launch lim body sys user ports}
    (stand : Llama2c.LaunchFor engineElf loaded tid launch lim body sys user ports) : SoloOwners tid loaded.external := by
  obtain ⟨exe,choice,_,_,built⟩ := stand.loaded
  obtain ⟨interpreter,eq⟩ := VM.load_eq_build exe _ launch choice tid built
  rw [eq]
  constructor
  · intro id t found
    have only := VM.build_only exe _ launch choice tid interpreter id t found
    subst id
    change (({ current := some tid } : KernelData).setTask tid _).task? tid = some t at found
    simp only [task?_setTask,ite_true,Option.some.injEq] at found
    subst t
    exact ⟨rfl,rfl⟩
  · intro _ _
    let group : LinuxUser.Process := { Process.afterExec launch.keptLimits launch.inherited.ignoredSignals with
      externalParent := launch.inherited.parentTgid.map .pid, childSubreaper := launch.inherited.childSubreaper
      unkillableCleared := launch.inherited.unkillableCleared && tid.toProcessId == ProcessId.namespaceInit }
    refine ⟨group,?_,rfl⟩
    change ((∅ : Std.TreeMap ProcessId LinuxUser.Process).insert tid.toProcessId group).get? tid.toProcessId = some group
    simp

private theorem soloActionsAtLaunch {loaded tid launch lim body sys user ports}
    (stand : Llama2c.LaunchFor engineElf loaded tid launch lim body sys user ports) :
    Files.defaultActions loaded.external := by
  obtain ⟨exe,choice,_,_,built⟩ := stand.loaded
  obtain ⟨interpreter,eq⟩ := VM.load_eq_build exe _ launch choice tid built
  rw [eq]
  intro id proc found signal
  change ((∅ : Std.TreeMap ProcessId Process).insert tid.toProcessId _)[id]? = some proc at found
  rw [Std.TreeMap.getElem?_insert] at found
  split at found
  · cases found
    exact Files.after_exec_actions launch.keptLimits launch.inherited.ignoredSignals signal
  · contradiction

theorem SoloOwners.user {tid k} (owners : SoloOwners tid k) (sr : KernelData.UserExecution k tid) :
    ∃ p, k.process? sr.task.process = some p := by
  have found := TaskAt.lookup sr.toTaskAt
  obtain ⟨p,group,_⟩ := owners.group _ found
  exact ⟨p,(owners.owner _ _ found).2 ▸ group⟩

theorem SoloOwners.frame {tid k u} (old : SoloOwners tid k)
    (tasks : ∀ id, (u.task? id).map Task.process = (k.task? id).map Task.process)
    (groups : u.processes = k.processes) : SoloOwners tid u := by
  have prior {id t} (found : u.task? id = some t) : ∃ q, k.task? id = some q ∧ q.process = t.process := by
    apply Option.map_eq_some_iff.mp
    rw [← tasks,found]; rfl
  constructor
  · intro id t found
    obtain ⟨q,row,eq⟩ := prior found
    simpa only [← eq] using old.owner _ _ row
  · intro t found
    obtain ⟨q,row,_⟩ := prior found
    simpa only [KernelData.process?,groups] using old.group q row

theorem SoloOwners.modifyTask {tid k} (old : SoloOwners tid k) (who : Tid) (f : Task → Task)
    (kept : ∀ t, (f t).process = t.process) : SoloOwners tid (k.modifyTask who f) := by
  apply old.frame (u := k.modifyTask who f) _ rfl
  intro id
  rw [task?_modifyTask]
  split
  · subst id
    simp only [Option.map_map, Function.comp_def,kept]
  · rfl

theorem SoloOwners.modifyProcess {tid k} (old : SoloOwners tid k) (pid : ProcessId)
    (f : Process → Process) (kept : ∀ p, (f p).leaderExitStatus = p.leaderExitStatus) :
    SoloOwners tid (k.modifyProcess pid f) := by
  refine ⟨old.owner,?_⟩
  intro t row
  obtain ⟨p,group,alive⟩ := old.group t row
  rw [Procs.process?_modifyProcess]
  split
  · rename_i same
    subst pid
    rw [group,Option.map_some]
    refine ⟨_,rfl,?_⟩
    have leader := (Option.map_eq_none_iff.mp alive : p.leaderExitStatus = none)
    simp [Process.exitStatus,kept,leader]
  · exact ⟨p,group,alive⟩

private theorem SoloOwners.withCurrent {tid k} (old : SoloOwners tid k) (sel : Option Tid) :
    SoloOwners tid {k with current := sel} := ⟨old.owner,old.group⟩

/-- Committing a group death sets groupExit. Its leader's wait status is still
unpublished, even when the task has already entered one of the cleanup stages. -/
theorem SoloOwners.staged {tid k} (old : SoloOwners tid k) (pid proc status members) :
    SoloOwners tid (VM.startGroupExitMembers k pid proc status members) := by
  unfold VM.startGroupExitMembers
  dsimp only
  apply SoloOwners.withCurrent
  apply List.foldlRecOn (motive := SoloOwners tid)
  · refine SoloOwners.modifyProcess ?_ _ _ ?_
    · exact ⟨old.owner,old.group⟩
    · exact fun _ => rfl
  · rintro v prior ⟨id,task⟩ _
    have retarget := Procs.retarget_invariant (SoloOwners tid)
      (fun _ _ h => h.modifyTask _ _ (fun _ => rfl)) v id task (~~~task.blockedSignals) prior
    unfold Syscalls.Exit.beginThread
    simp only [Id.run]
    split
    · exact prior
    · repeat' split
      all_goals dsimp only [pure]
      all_goals first
        | (apply SoloOwners.modifyTask retarget; exact fun _ => rfl)
        | (refine SoloOwners.modifyProcess ?_ _ _ ?_
           · apply SoloOwners.modifyTask retarget; exact fun _ => rfl
           · exact fun _ => rfl)

/-- The task table is a singleton whenever it contains the launched thread. -/
theorem SoloOwners.singleton {tid k} (old : SoloOwners tid k) {task}
    (row : k.task? tid = some task) : k.tasks.toList = [(tid,task)] := by
  have member : (tid,task) ∈ k.tasks.toList := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr row
  have every {pair : Tid × Task} (hit : pair ∈ k.tasks.toList) : pair = (tid,task) := by
    obtain ⟨id,t⟩ := pair
    have entry : k.task? id = some t := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hit
    obtain rfl := (old.owner _ _ entry).1
    cases Option.some.inj (entry.symm.trans row)
    rfl
  have distinct := k.tasks.distinct_keys_toList
  cases list : k.tasks.toList with
  | nil => simp [list] at member
  | cons pair rest =>
    obtain rfl := every (show pair ∈ k.tasks.toList by simp [list])
    cases rest with
    | nil => rfl
    | cons other tail =>
      obtain rfl := every (show other ∈ k.tasks.toList by simp [list])
      rw [list,List.pairwise_cons] at distinct
      exact absurd (show compare tid tid = .eq by simp) (distinct.1 _ (.head _))

/-- The kernel postpones cleanup if any group member has a robust list or a
clear-child-TID address. The fast-path test reads both words. -/
theorem fatalWithCleanup {k : KernelData} {pid proc id task}
    (status : ExitStatus) (group : k.process? pid = some proc)
    (member : (id,task) ∈ k.threadsInOrder pid)
    (work : task.robustHead ≠ 0 ∨ task.clearChildTid ≠ 0)
    (ordinary : pid ≠ .namespaceInit) :
    Syscalls.runOutcome k [] (Syscalls.Exit.fatal pid status) =
      .ok ⟨.exits,VM.startGroupExitMembers k pid proc status (k.threadsInOrder pid),[]⟩ := by
  have permitted : pid.requireNotGlobalInit k.hostFacts.nestedPidNamespace = .ok () := by
    simp [ProcessId.requireNotGlobalInit,ordinary]
  apply VM.runOutcome_of_run (growths := none) (cpu' := {})
  simp only [Syscalls.Exit.fatal,bind,StateT.bind,get,getThe,MonadStateOf.get,StateT.get,
    pure,StateT.run,Except.bind,Except.pure]
  conv => lhs; arg 2; whnf
  generalize check : ProcessId.requireNotGlobalInit _ _ = checked
  rw [permitted] at check
  subst checked
  conv => lhs; arg 2; whnf
  dsimp only
  conv => lhs; arg 2; whnf
  simp only [group,Syscalls.modifyKernel,Syscalls.setKernel,bind,StateT.bind,get,getThe,
    MonadStateOf.get,StateT.get,pure,StateT.pure,Except.bind,Except.pure,modify,modifyGet,
    MonadStateOf.modifyGet,StateT.modifyGet]
  split
  · rename_i inline
    have zero := (List.all_eq_true.mp (Bool.and_eq_true_iff.mp inline).2) _ member
    simp only [Bool.and_eq_true,beq_iff_eq] at zero
    rcases work with robust | clear
    · exact (robust zero.1.1).elim
    · exact (clear zero.1.2).elim
  · rfl

/-- For default dispositions a run trap stages the sole group's exit or
publishes the exit immediately. Neither the target's parent nor the group
status has to be fixed in advance. -/
theorem SoloOwners.liveTrapStaged {tid s id cause growth u es} (old : SoloOwners tid s.external)
    (ref : KernelData.TaskAt s.external id) (ordinary : ref.task.process ≠ .namespaceInit)
    (actions : Files.defaultActions s.external) (phase : ref.task.phase = .trapped cause)
    (files : VM.TerminalFilesQuiet s.external ref.task.fileTable) (alive : Ladder.exitStatus? es = none)
    (step : Engine.trapped P s ref cause growth = .next u es) :
    ∃ proc sig, s.external.process? ref.task.process = some proc ∧
      u = {s with external :=
        VM.startGroupExitMembers s.external ref.task.process proc (.killed sig true) (s.external.threadsInOrder ref.task.process)} ∧ es = [.trap id cause] := by
  have row := TaskAt.lookup ref
  obtain ⟨rfl,identity⟩ := old.owner _ _ row
  obtain ⟨proc,group,_⟩ := old.group _ row
  have found : s.external.process? ref.task.process = some proc := identity ▸ group
  have member : (id,ref.task) ∈ s.external.threadsInOrder ref.task.process := by
    simp [KernelData.threadsInOrder,Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr row]
  cases gap : Signal.pastEndGap s.external ref.task cause with
  | true => simp [Engine.trapped,found,gap] at step
  | false =>
    cases route : (if Signal.pastEndFault s.external ref.task cause then some Signal.SIGBUS
        else Signal.trapSignal cause s) with
    | none => simp [Engine.trapped,found,gap,route] at step
    | some sig =>
      have unhandled := forcedHandler_of_disposition (task := ref.task) (actions _ _ found sig)
      have result := EngineProjection.trapped_default ref found P cause growth
        (show EngineProjection.trapRoute s ref.task cause = .ok sig from by
          cases eof : Signal.pastEndFault s.external ref.task cause <;>
            simp [eof] at route <;> simp [EngineProjection.trapRoute,gap,eof,route]) unhandled
      rw [result] at step
      simp only [KernelData.clearUnkillable,beq_eq_false_iff_ne.mpr ordinary,Bool.false_eq_true,ite_false] at step
      by_cases work : ref.task.robustHead ≠ 0 ∨ ref.task.clearChildTid ≠ 0
      · rw [fatalWithCleanup _ found member work ordinary] at step
        cases step
        exact ⟨proc,sig,found,rfl,rfl⟩
      · have robust : ref.task.robustHead = 0 := Classical.byContradiction (fun h => work (.inl h))
        have clear : ref.task.clearChildTid = 0 := Classical.byContradiction (fun h => work (.inr h))
        cases fatal : Syscalls.runOutcome s.external [] (Syscalls.Exit.fatal ref.task.process (.killed sig true)) with
        | error stop => rw [fatal] at step; cases stop <;> contradiction
        | ok r =>
          have log := inlineFatalReports (.killed sig true) row (old.singleton row) (.inr (.inl ⟨_,phase⟩)) found ordinary robust clear files fatal
          simp only [fatal,log] at step
          cases step
          contradiction

theorem SoloOwners.attempt {tid k u id i} (old : SoloOwners tid k.external)
    (sr : KernelData.UserExecution k.external id)
    (ran : Attempt.run P k sr i = .completed u ∨ Attempt.run P k sr i = .syscall u ∨
      ∃ trap, Attempt.run P k sr i = .trap trap u) : SoloOwners tid u.external := by
  obtain ⟨_,groups,rows⟩ := Files.attempt_processes generatedPlatformFrame i sr ran
  exact old.frame rows groups

theorem SoloOwners.network {tid k u id event log} (old : SoloOwners tid k.external)
    (step : Engine.step P k (.network id event) = .next u log) : SoloOwners tid u.external := by
  have view := EngineProjection.network_view step
  have tasks := congrArg (fun v : EngineProjection.EngineSocketView => v.machine.external.tasks) view
  exact old.frame (fun id => congrArg (fun tab : Std.TreeMap Tid LinuxUser.Task compare => (tab.get? id).map Task.process) tasks)
    (congrArg (fun v : EngineProjection.EngineSocketView => v.machine.external.processes) view)

theorem SoloOwners.trigger {tid k u id ans log} (old : SoloOwners tid k.external)
    (step : Engine.step P k (.trigger id ans) = .next u log) : SoloOwners tid u.external := by
  rcases VM.engine_trigger_every P k id ans with rejected | ⟨_,_,_,_,_,_,_,accepted,_⟩
  · rw [step] at rejected; contradiction
  · obtain ⟨rfl,_⟩ := Step.Result.next.inj (step.symm.trans accepted)
    exact old.frame (fun _ => rfl) rfl

theorem SoloOwners.reap {tid k u pid log} (old : SoloOwners tid k.external)
    (step : Engine.step P k (.reapExternal pid) = .next u log) : SoloOwners tid u.external := by
  simp only [Engine.step] at step
  split at step <;> try contradiction
  split at step <;> try contradiction
  rename_i next reaped
  cases step
  unfold KernelData.reapExternal at reaped
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at reaped
  obtain ⟨p,lookup,_,dead,rfl⟩ := reaped
  have prior {id t} (found : (k.external.reapProcess pid).task? id = some t) :
      ∃ q, k.external.task? id = some q ∧ q.process = t.process := by
    change (k.external.reapProcess pid).tasks[id]? = some t at found
    simp only [KernelData.reapProcess,Std.TreeMap.getElem?_map] at found
    obtain ⟨q,row,rfl⟩ := Option.map_eq_some_iff.mp found
    exact ⟨q,row,by split <;> first | rfl | split <;> rfl⟩
  constructor
  · intro id t found
    obtain ⟨q,row,eq⟩ := prior found
    exact ⟨(old.owner _ _ row).1,eq ▸ (old.owner _ _ row).2⟩
  intro t found
  obtain ⟨q,row,_⟩ := prior found
  obtain ⟨proc,group,live⟩ := old.group q row
  have off : compare pid tid.toProcessId ≠ .eq := by
    intro eq
    have same : pid = tid.toProcessId := Std.LawfulEqCmp.eq_of_compare eq
    cases same
    cases Option.some.inj (lookup.symm.trans group)
    simp [live,guard] at dead
  refine ⟨proc,?_,live⟩
  simpa only [KernelData.reapProcess,KernelData.process?,Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_erase,off,ite_false] using group

/-- Installing a saved syscall, parked context or resumed user phase keeps the
same task and group. -/
theorem SoloOwners.phase {tid k id t} (old : SoloOwners tid k) (row : k.task? id = some t) (phase : Task.Phase) :
    SoloOwners tid (k.setTask id {t with phase}) := by
  apply old.frame (u := k.setTask id {t with phase}) _ rfl
  intro who
  rw [task?_setTask]
  split
  · rename_i eq
    cases eq; simp only [row,Option.map_some]
  · rfl

/-- A live standalone run has the same sequence of kernel edits used by the joint
run frame. In the trap case the sole group must stage its cleanup. -/
theorem soloRunEdits {loaded tid launch lim body sys user ports past s u i es}
    (stand : Llama2c.LaunchFor engineElf loaded tid launch lim body sys user ports)
    (safe : Llama2c.PrefixSafe loaded tid ports) (history : AdmittedEdges loaded past s)
    (prior : ∀ e ∈ past, Ladder.exitStatus? e.events = none)
    (old : SoloOwners tid s.external) (actions : Files.defaultActions s.external)
    (step : Engine.step P s (.run i) = .next u es) (alive : Ladder.exitStatus? es = none) :
    KernelFrame.RunEdits s.external u.external ∧ SoloOwners tid u.external := by
  let R (k v : KernelData) := KernelFrame.RunEdits k v ∧ (SoloOwners tid k → SoloOwners tid v)
  have attempt := @Files.attempt_relation KernelFrame.RunEdits KernelFrame.RunEdits.trans
    (fun s u stamp fault ran => .generated (generatedPlatformFrame s u stamp fault ran))
    (fun h => .repair h) (fun h => .growth h)
  rcases Files.run_relation_or_trapped R
      (fun i caller h => ⟨attempt i caller h,fun base => base.attempt caller h⟩)
      (fun caller entry h => ⟨h.1.trans (.syscall caller entry),
        fun base => (h.2 base).phase (TaskAt.lookup caller.toTaskAt) _⟩) step with
    result | ⟨id,sr,mid,cause,ref,_,_,ran,_,result,done_⟩
  · exact ⟨result.1,result.2 old⟩
  · have valid := result.2 old
    obtain ⟨task,row,phase⟩ := Procs.attempt_trap_phase i sr ran
    cases Option.some.inj ((TaskAt.lookup ref).symm.trans row)
    have outcome : Attempt.run P s sr i = .completed mid ∨ Attempt.run P s sr i = .syscall mid ∨
        ∃ trap, Attempt.run P s sr i = .trap trap mid := .inr (.inr ⟨cause,ran⟩)
    have groups := (Files.attempt_processes generatedPlatformFrame i sr outcome).2.1
    have who := (old.owner _ _ (TaskAt.lookup sr.toTaskAt)).1
    subst id
    have ordinary : ref.task.process ≠ .namespaceInit := by
      rw [(valid.owner _ _ (TaskAt.lookup ref)).2]
      intro eq
      exact (Nat.ne_of_gt stand.child.1) (congrArg ProcessId.val eq)
    obtain ⟨proc,sig,found,rfl,_⟩ := valid.liveTrapStaged ref ordinary
      (fun pid p seen => actions pid p (by simpa only [KernelData.process?,groups] using seen))
      phase (terminalTrapFiles safe history prior sr ref ran) alive done_
    exact ⟨result.1.trans (.groupExit sig found ordinary),valid.staged _ _ _ _⟩

/-- An idle or occupied solo engine cannot resume any task on a live T1p prefix:
the engine has no task blocked at a syscall. -/
theorem noSoloResume {loaded tid ports past s} (safe : Llama2c.PrefixSafe loaded tid ports)
    (admitted : AdmittedEdges loaded past s) (live : ∀ e ∈ past, Ladder.exitStatus? e.events = none)
    (id : Tid) (answers : List Syscalls.Answer) :
    Engine.step P s (.resume id answers) = .reject := by
  have eq := (extend_solo_prefix admitted live []).1
  simp only [Ladder.trace,List.append_nil] at eq
  have clean := (ProvableZdr.Gate.LinuxLemmas.prefix_state safe (past.map Edge.decision)).completions
  rw [eq] at clean
  exact VM.engine_resume_notBlocked _ answers (fun t row => (clean id t row).2.1)

/-- Only the running syscall and its unfinished cleanup or release may return
a live successor. Notification has no such edge even with a modeled parent. -/
theorem soloReplyCases {tid s ans u es} (old : SoloOwners tid s.external) (modes : SoloModes s.external)
    (ordinary : tid.toProcessId ≠ .namespaceInit) (clean : NoHiddenCompletions s)
    (step : Engine.step P s (.reply ans) = .next u es) (live : Ladder.exitStatus? es = none) :
    (∃ (call : KernelData.PendingSyscall s.external tid) (r : Syscalls.Result),
      s.external.pendingSyscall? tid = some call ∧
      Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
        (Engine.syscallArguments call.entry.context) ans (Engine.cpuInfo P) = .ok r ∧
      Engine.completeSyscall P s tid r = .next u es) ∨
    (∃ t work r, s.external.current = some tid ∧ s.external.task? tid = some t ∧
      t.phase = .exiting work ∧ (work.stage = .cleanup ∨ work.stage = .release) ∧
      Syscalls.runOutcome s.external ans (Syscalls.advanceExit work) (Engine.cpuInfo P) = .ok r ∧
      Engine.completeSyscall P s tid r = .next u es) := by
  rcases reply_cases (s := s) (answers := ans) (u := u) (es := es)
      (fun id task row => (clean id task row).1) step with ⟨_,_,notified,_⟩ | ⟨id,sel,branches⟩
  · obtain ⟨_,_,_,_,_,_,rfl,_⟩ := TwoProcessFrame.notify_exit notified
    cases live
  · rcases branches with ⟨call,r,found,ran,done_⟩ | ⟨t,work,r,row,phase,ran,done_⟩ |
        ⟨t,r,row,phase,_,_⟩ | ⟨t,ctx,address,r,row,phase,_,_⟩
    · obtain rfl := (old.owner _ _ (TaskAt.lookup call.toTaskAt)).1
      exact .inl ⟨call,r,found,ran,done_⟩
    · obtain ⟨rfl,identity⟩ := old.owner _ _ row
      cases stage : work.stage with
      | cleanup | release =>
        all_goals exact .inr ⟨t,work,r,sel,row,phase,by simp [stage],ran,done_⟩
      | notify =>
        obtain ⟨proc,group,_⟩ := old.group _ row
        obtain ⟨exits,status,events⟩ := soloNotifyEnded sel row (old.singleton row) phase stage
          (identity ▸ ordinary) (identity ▸ group) ran
        rw [(completeSyscall_exits exits done_).2.1,events] at live
        cases live
    · have mode := modes _ _ row
      simp [phase,SoloMode] at mode
    · have mode := modes _ _ row
      simp [phase,SoloMode] at mode

/-- Scheduling at a single-threaded live cut can only retain the current
task or select that task's exit work. -/
theorem soloSchedule {tid s u es} (old : SoloOwners tid s.external)
    (modes : SoloModes s.external) (clean : NoHiddenCompletions s)
    (step : Engine.step P s (.schedule tid) = .next u es) :
    (u = s ∨ u = {s with external.current := some tid}) ∧ es = [] := by
  by_cases here : s.external.current = some tid
  · obtain ⟨rfl,rfl⟩ := schedule_current here step
    exact ⟨.inl rfl,rfl⟩
  have actual := step
  simp only [Engine.step] at actual
  split at actual <;> try contradiction
  unfold Engine.schedule at actual
  cases registered : s.external.taskAt? tid with
  | none => simp [registered] at actual
  | some ref =>
    have row := TaskAt.lookup ref
    cases cur : s.external.current with
    | some other =>
      have diff : other ≠ tid := fun h => here (h ▸ cur)
      have absent : s.external.task? other = none := by
        cases f : s.external.task? other with
        | none => rfl
        | some t => exact (diff (old.owner _ _ f).1).elim
      cases ph : ref.task.phase <;>
        simp [registered,cur,diff,absent,ph] at actual <;>
        repeat' (split at actual <;> try contradiction)
    | none =>
      have mode := modes tid _ row
      cases ph : ref.task.phase with
      | parked | starting | exec => all_goals simp [SoloMode,ph] at mode
      | interrupted entry code => exact ((clean _ _ row).2.2 _ _ ph).elim
      | blocked entry wait => exact ((clean _ _ row).2.1 _ _ ph).elim
      | exiting w =>
        have eq : Step.Result.next {s with external.current := some tid} [] = .next u es := by
          simpa [registered,cur,ph,Task.exitWork] using actual
        cases eq
        exact ⟨.inr rfl,rfl⟩
      | user | syscall | trapped => all_goals simp [registered,cur,ph] at actual

/-- Both live exit-work stages preserve the tables used by the following
decision. The release consumes the actual standalone descriptor table. -/
theorem soloStageReply {loaded tid ports past s u es ans t work r}
    (safe : Llama2c.PrefixSafe loaded tid ports) (history : AdmittedEdges loaded past s)
    (live : ∀ e ∈ past, Ladder.exitStatus? e.events = none)
    (old : SoloOwners tid s.external) (modes : SoloModes s.external) (actions : Files.defaultActions s.external)
    (clean : NoHiddenCompletions s) (cur : s.external.current = some tid)
    (row : s.external.task? tid = some t) (phase : t.phase = .exiting work)
    (early : work.stage = .cleanup ∨ work.stage = .release)
    (ran : Syscalls.runOutcome s.external ans (Syscalls.advanceExit work) (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) :
    SoloOwners tid u.external ∧ SoloModes u.external ∧ Files.defaultActions u.external := by
  have noWait : work.wait = none := by simpa only [phase,SoloMode] using modes tid t row
  have changed : r.outcome = .exits ∧ SoloStageUpdate s.external r.kernel tid work := by
    rcases early with cleanup | release
    · exact soloCleanup cur row (fun id t e w f b => ((clean id t f).2.1 e w b).elim) cleanup ran
    · obtain ⟨out,next⟩ := soloRelease cur row (old.singleton row) phase release noWait
        (soloTerminalFiles safe history live row) ran
      exact ⟨out,s.external,{work with stage := .notify},rfl,rfl,rfl,next⟩
  have acted := (Files.MetaWalk.Yields.runOutcome (Files.MetaWalk.Yields.advanceExit work) ran).1.actions actions
  rw [(completeSyscall_exits changed.1 done_).1]
  refine ⟨?_,?_,acted⟩
  all_goals obtain ⟨v,w,tasks,groups,wait,next⟩ := changed.2
  · rw [next]
    apply SoloOwners.withCurrent
    apply SoloOwners.modifyTask (k := v) _ tid (fun t => {t with phase := .exiting w}) (fun _ => rfl)
    apply old.frame _ groups
    intro id
    simp only [KernelData.task?,tasks]
  · rw [next]
    apply SoloModes.modify (k := v) (id := tid) (f := fun x => {x with phase := .exiting w})
    · intro id t f
      exact modes id t (by simpa only [KernelData.task?,tasks] using f)
    · exact fun _ _ => wait.trans noWait

end ProvableZdr.Gate.Proof.Extra.EngineReplay
