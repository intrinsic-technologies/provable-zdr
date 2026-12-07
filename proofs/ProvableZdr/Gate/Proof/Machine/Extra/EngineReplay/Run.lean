import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SinkPipe
import ProvableZdr.Gate.TraceProofs.ProjectionRun
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Run

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUserProofs.EngineProjection

/-- What an instruction attempt leaves alone: the pipes, the open descriptions and the
descriptor table of a task. -/
private def rows (who : Tid) (k u : KernelData) : Prop :=
  u.pipes = k.pipes ∧ u.openFiles = k.openFiles ∧
    ((u.task? who).bind fun t => u.fileTable? t.fileTable) = (k.task? who).bind fun t => k.fileTable? t.fileTable

private theorem rows.trans {who : Tid} {k u v : KernelData} (a : rows who k u) (b : rows who u v) :
    rows who k v := ⟨b.1.trans a.1,b.2.1.trans a.2.1,b.2.2.trans a.2.2⟩

private theorem setPhase (k : KernelData) (who id : Tid) (task : Task) (phase : Task.Phase)
    (found : k.task? id = some task) : rows who k (k.setTask id {task with phase}) := by
  refine ⟨rfl,rfl,?_⟩
  by_cases same : id = who
  · subst who; simp only [task?_setTask,ite_true,found,Option.bind_some]; rfl
  · simp only [task?_setTask,ite_eq_right same]; rfl

private theorem modifiedRows (k : KernelData) (who id : Tid) (f : Task → Task)
    (same : ∀ x, (f x).fileTable = x.fileTable) : rows who k (k.modifyTask id f) := by
  refine ⟨rfl,rfl,?_⟩
  simp only [task?_modifyTask]
  by_cases atId : id = who
  · subst who
    simp only [ite_true]
    cases slot : k.task? id with
    | none => rfl
    | some x =>
      change k.fileTable? (f x).fileTable = k.fileTable? x.fileTable
      rw [same]
  · rw [ite_eq_right atId]
    rfl

private theorem attemptPipes (who : Tid) {j u : KernelState} {tid} {i : StepInputs}
    (task : KernelData.UserExecution j.external tid)
    (ran : Attempt.run P j task i = .completed u ∨ Attempt.run P j task i = .syscall u ∨
      ∃ fault, Attempt.run P j task i = .trap fault u) : rows who j.external u.external := by
  apply Files.attempt_relation (rows who) rows.trans _ _ _ i task ran
  · intro s u stamp f raw
    obtain ⟨b,change⟩ := (generatedPlatformFrame s u stamp f raw).changes
    rcases change with eq | ⟨id,task,trap,_,found,_,eq⟩
    · rw [eq]; exact ⟨rfl,rfl,rfl⟩
    · rw [eq]; exact setPhase {s.external with backing := b} who id task (.trapped trap) found
  · intro k u tid fault repair
    unfold Attempt.repairWrite? at repair
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at repair
    obtain ⟨_,_,_,_,_,_,_,_,_,copy,rfl⟩ := repair
    unfold KernelData.copyFilePage at copy
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at copy
    obtain ⟨_,_,⟨_,_⟩,_,rfl⟩ := copy
    exact rows.trans (show rows who k _ from ⟨rfl,rfl,rfl⟩) (modifiedRows _ _ _ _ (fun _ => rfl))
  · intro k u tid trap fails growth
    obtain ⟨_,_,_,_,_,_,_,_,_,rfl⟩ := growStack?_eq_some growth
    unfold StackGrowth.grow
    split <;> exact rows.trans (show rows who k _ from ⟨rfl,rfl,rfl⟩) (modifiedRows _ _ _ _ (fun _ => rfl))

private theorem nontrappingPipes (who : Tid) {s u : KernelState} {tid i es}
    {user : KernelData.UserExecution s.external tid} (found : s.external.userExecution? tid = some user)
    (kind : ∃ mid, Attempt.run P s user i = .completed mid ∨ Attempt.run P s user i = .syscall mid)
    (actual : Engine.step P s (.run i) = .next u es) : rows who s.external u.external := by
  rcases Files.run_relation_or_trapped (rows who) (fun _ t h => attemptPipes who t h)
      (fun caller entry h => rows.trans h (setPhase _ _ _ _ _ (TaskAt.lookup caller.toTaskAt))) actual with
      keep | ⟨tid',task,_,_,_,current,lookup,ran,_⟩
  · exact keep
  obtain rfl := Option.some.inj (user.selected.symm.trans current)
  cases Option.some.inj (found.symm.trans lookup)
  obtain ⟨_,pass | pass⟩ := kind <;> rw [pass] at ran <;> contradiction

/-- The two nontrapping instruction outcomes append the actual same-input solo decision.
The successor carries the newly saved entry or the new user registers and file agreement. -/
theorem advanceRun {run joint loaded past j s finish i events}
    (held : ProjectionPrefix run joint loaded run.steps past s) (source : NextSource run past j s)
    {jr : KernelData.UserExecution j.external run.tid} (found : j.external.userExecution? run.tid = some jr)
    (clear : NoChildNotification ⟨j,.run i,finish,events⟩) (retry : TrapRetryUser P run.tid i.tsc i.pageFaultPresent)
    (kind : (Attempt.run P j jr i = .completed finish ∧ finish.Current_Event = .No_Event) ∨
      ∃ mid, Attempt.run P j jr i = .syscall mid)
    (actual : Engine.step P j (.run i) = .next finish events) :
    ∃ next, events = [] ∧ Engine.step P s (.run i) = .next next events ∧
      ProjectionPrefix run joint loaded (run.steps ++ [⟨j,.run i,finish,events⟩])
        (past ++ [⟨s,.run i,next,events⟩]) next ∧
      RunSuccess run.tid run.sink soloPorts.sink (LiveOpen run.tid 7) finish next ∧
      Llama2c.pipeBytes finish run.source = Llama2c.pipeBytes next soloPorts.source ∧
      SinkPair run.sink finish next ∧ FilePair run finish next := by
  have atTask := TaskAt.lookup jr.toTaskAt
  have user : jr.task.phase = .user := by
    have hu := jr.user
    change jr.task.phase.isUser = true at hu
    cases ph : jr.task.phase <;> first | rfl | simp [ph,Task.Phase.isUser] at hu
  have cpu := ChildMode.user_entry (source.context _ atTask (.inl user)) (by rw [atTask]; exact congrArg some user)
  have alive : jr.task.exitWork = none := by rw [Task.exitWork,user]
  have nontrap : ∃ mid, Attempt.run P j jr i = .completed mid ∨ Attempt.run P j jr i = .syscall mid := by
    rcases kind with ⟨ran,_⟩ | ⟨mid,ran⟩
    · exact ⟨_,.inl ran⟩
    · exact ⟨mid,.inr ran⟩
  have jointPipes := nontrappingPipes run.tid found nontrap actual
  have view : RunView run.tid run.sink soloPorts.sink j s :=
    ⟨congrArg (@Machine.ThreadContext.capture Unit) cpu.view,cpu.ext.sink,
      cpu.ext.jointSelected.trans cpu.ext.soloSelected.symm,cpu.ext.phase,cpu.ext.pages⟩
  obtain ⟨sr,lookup⟩ := view.caller jr
  have pair := profile_run jr sr cpu (profileStepPair_of_hooks (liveOpen_hooks ..)) (liveOpen_repairs ..) retry
  have soloPass : ∃ mid, Attempt.run P s sr i = .completed mid ∨ Attempt.run P s sr i = .syscall mid := by
    obtain ⟨mid,done_ | done_⟩ := nontrap <;> rw [done_] at pair <;>
      generalize outcome : Attempt.run P s sr i = res at pair <;> cases pair
    · exact ⟨_,.inl rfl⟩
    · exact ⟨_,.inr rfl⟩
  have advance {next} (silent : events = []) (matched : Engine.step P s (.run i) = .next next events)
      (same : SameChildStep run.tid run.sink soloPorts.sink ⟨j,.run i,finish,events⟩ ⟨s,.run i,next,events⟩)
      (post : RunSuccess run.tid run.sink soloPorts.sink (LiveOpen run.tid 7) finish next) :
      ∃ next, events = [] ∧ Engine.step P s (.run i) = .next next events ∧
        ProjectionPrefix run joint loaded (run.steps ++ [⟨j,.run i,finish,events⟩])
          (past ++ [⟨s,.run i,next,events⟩]) next ∧
        RunSuccess run.tid run.sink soloPorts.sink (LiveOpen run.tid 7) finish next ∧
        Llama2c.pipeBytes finish run.source = Llama2c.pipeBytes next soloPorts.source ∧
        SinkPair run.sink finish next ∧ FilePair run finish next := by
    have soloPipes := nontrappingPipes run.tid lookup soloPass matched
    refine ⟨next,silent,matched,?_,post,?_,
      ((source.sinkPair atTask alive).jointTables jointPipes.1 jointPipes.2.1).soloTables soloPipes.1 soloPipes.2.1,
      ((source.files _ atTask alive).joint (.ofRows jointPipes.2.2 jointPipes.2.1 jointPipes.1)).solo
        (.ofRows soloPipes.2.2 soloPipes.2.1 soloPipes.1)⟩
    · apply held.advance (source.live jr.task atTask alive) clear
        (by simp [ChildSink.selected,jr.selected]) actual (.paired matched same) same.2.2.2.2.1
      exact .equal (List.append_nil _)
    · simpa only [Llama2c.pipeBytes,KernelData.pipe?,jointPipes.1,soloPipes.1] using source.input _ atTask (.inl user)
  rcases kind with ⟨completed,event⟩ | ⟨mid,syscall⟩
  · obtain ⟨next,silent,matched,same,post⟩ := paired_completed_run found cpu
      (liveOpen_hooks ..) (liveOpen_repairs ..) retry completed event actual
    exact advance silent matched same (.user post)
  · obtain ⟨next,saved,silent,matched,same,left,right,post⟩ := paired_profile_syscall_with found cpu
      (liveOpen_hooks ..) (liveOpen_repairs ..) (liveOpen_phase run.tid 7 run.sink soloPorts.sink) retry syscall actual
    exact advance silent matched same (.syscall saved left right post)

/-- A nontrapping run leaves a live user thread or the just-saved syscall entry.
Only the latter can require enabling an answer at the new source. -/
theorem runSource {run : ChildRun} {past : List Edge} {j s : KernelState}
    (success : RunSuccess run.tid run.sink soloPorts.sink (LiveOpen run.tid 7) j s)
    (live : ∀ e ∈ past, Ladder.exitStatus? e.events = none)
    (input : (j.external.task? run.tid).map Task.phase = some .user →
      Llama2c.pipeBytes j run.source = Llama2c.pipeBytes s soloPorts.source)
    (output : SinkPair run.sink j s) (files : FilePair run j s)
    (enabled : ∀ (_ : KernelData.PendingSyscall j.external run.tid) ans u es,
      Engine.step P j (.reply ans) = .next u es → ∃ v ev, Engine.step P s (.reply ans) = .next v ev) :
    NextSource run past j s := by
  have phase {t} (found : j.external.task? run.tid = some t) :
      t.phase = .user ∨ ∃ entry, t.phase = .syscall entry := by
    cases success with
    | user entry => exact .inl (by simpa [found] using entry.active)
    | syscall saved before _ _ => exact .inr ⟨saved,by simpa [found] using before⟩
  refine ⟨fun _ _ _ => live,fun _ _ _ => childSem_of_runSuccess success,enabled,?_,?_,?_,?_,?_,
    fun _ _ _ => output,fun _ _ _ => files⟩
  · intro t entry found waiting
    rcases phase found with ph | ⟨_,ph⟩ <;> rcases waiting with ⟨_,w⟩ | ⟨_,w⟩ <;> rw [ph] at w <;> contradiction
  · intro t cause found trap
    rcases phase found with ph | ⟨_,ph⟩ <;> rw [ph] at trap <;> contradiction
  · intro t found active
    rcases active with user | ⟨_,parked⟩
    · exact input (by simp [found,user])
    · rcases phase found with ph | ⟨_,ph⟩ <;> rw [ph] at parked <;> cases parked
  · intro t w found exiting
    rcases phase found with ph | ⟨_,ph⟩ <;> rw [ph] at exiting <;> contradiction
  · intro last status _ paid
    have seen : Event.exit run.tid.toProcessId status ∈ past.flatMap Edge.events := by simp [paid]
    obtain ⟨e,h,hit⟩ := List.mem_flatMap.mp seen
    exact nomatch List.findSome?_eq_none_iff.mp (live e h) (.exit run.tid.toProcessId status) hit

/-- Advance the prefix and all next-source fields together. An issued syscall consumes
its own same-answer handler theorem at the resulting saved entry. -/
theorem advanceLiveRunAt {run joint loaded past j s finish i events}
    (held : ProjectionPrefix run joint loaded run.steps past s) (source : NextSource run past j s)
    {jr : KernelData.UserExecution j.external run.tid} (found : j.external.userExecution? run.tid = some jr)
    (clear : NoChildNotification ⟨j,.run i,finish,events⟩) (retry : TrapRetryUser P run.tid i.tsc i.pageFaultPresent)
    (kind : (Attempt.run P j jr i = .completed finish ∧ finish.Current_Event = .No_Event) ∨
      ∃ mid, Attempt.run P j jr i = .syscall mid)
    (actual : Engine.step P j (.run i) = .next finish events)
    (enabled : ∀ {next}, Engine.step P s (.run i) = .next next events →
      RunSuccess run.tid run.sink soloPorts.sink (LiveOpen run.tid 7) finish next →
      ∀ (_ : KernelData.PendingSyscall finish.external run.tid) ans u es,
        Engine.step P finish (.reply ans) = .next u es → ∃ v ev, Engine.step P next (.reply ans) = .next v ev) :
    let edge := Edge.mk j (.run i) finish events
    let updated := {run with steps := run.steps ++ [edge]}
    ∃ next, let past' := past ++ [Edge.mk s (.run i) next events]
      ProjectionPrefix updated joint loaded updated.steps past' next ∧ NextSource updated past' finish next := by
  obtain ⟨next,silent,matched,walk,success,input,output,files⟩ :=
    advanceRun held source found clear retry kind actual
  refine ⟨next,⟨walk.history,walk.sink,walk.ledger,walk.ends⟩,
    runSource success ?_ (fun _ => input) output files (enabled matched success)⟩
  intro e member
  rcases List.mem_append.mp member with before | last
  · apply source.live jr.task (TaskAt.lookup jr.toTaskAt) _ e before
    have u := jr.user
    change jr.task.phase.isUser = true at u
    cases ph : jr.task.phase <;> simp_all [Task.Phase.isUser,Task.exitWork]
  · obtain rfl := List.mem_singleton.mp last
    simp [silent,Ladder.exitStatus?]

/-- A relation-wide reply certificate can also be used at the actual successor. -/
theorem advanceLiveRun {run joint loaded past j s finish i events}
    (held : ProjectionPrefix run joint loaded run.steps past s) (source : NextSource run past j s)
    {jr : KernelData.UserExecution j.external run.tid} (found : j.external.userExecution? run.tid = some jr)
    (clear : NoChildNotification ⟨j,.run i,finish,events⟩) (retry : TrapRetryUser P run.tid i.tsc i.pageFaultPresent)
    (kind : (Attempt.run P j jr i = .completed finish ∧ finish.Current_Event = .No_Event) ∨
      ∃ mid, Attempt.run P j jr i = .syscall mid)
    (actual : Engine.step P j (.run i) = .next finish events)
    (enabled : ∀ {next}, RunSuccess run.tid run.sink soloPorts.sink (LiveOpen run.tid 7) finish next →
      ∀ (_ : KernelData.PendingSyscall finish.external run.tid) ans u es,
        Engine.step P finish (.reply ans) = .next u es → ∃ v ev, Engine.step P next (.reply ans) = .next v ev) :
    let edge := Edge.mk j (.run i) finish events
    let updated := {run with steps := run.steps ++ [edge]}
    ∃ next, let past' := past ++ [Edge.mk s (.run i) next events]
      ProjectionPrefix updated joint loaded updated.steps past' next ∧ NextSource updated past' finish next :=
  advanceLiveRunAt held source found clear retry kind actual (fun _ success => enabled success)

end ProvableZdr.Gate.Proof.Extra.EngineReplay
