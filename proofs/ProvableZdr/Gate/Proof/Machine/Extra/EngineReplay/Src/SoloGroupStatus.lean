import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ExitCopies
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.ParentKillGroupStage
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SoloExitReady
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe
import ProvableZdr.Gate.LinuxLemmas.Close

/-! The standalone prefix carries the committed status of every staged child exit.
The prefix walk uses the reply preservation theorem below. A reply can stage work
during exit_group, pipe I/O, or signal delivery on return to user mode. -/
local macro "lx_checkInitExit%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Exit `LinuxUser.Syscalls.Exit.checkInitExit))
local macro "lx_commitGroup%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Exit `LinuxUser.Syscalls.Exit.commitGroup))
local macro "lx_finishSignalDelivery%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.Engine `LinuxUser.Engine.finishSignalDelivery))
local macro "lx_killProcessStep%" : term => do
  let fn := Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.Engine `LinuxUser.Engine.killProcessStep)
  `(@$fn:ident)
local macro "lx_notifyAfterWrite%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.notifyAfterWrite))
local macro "lx_notifyReaders%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.notifyReaders))
local macro "lx_notifyWriters%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.notifyWriters))
local macro "lx_pipeOf%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.pipeOf))
local macro "lx_readIterator%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.readIterator))
local macro "lx_readPass%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.readPass))
local macro "lx_setPipe%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.setPipe))
local macro "lx_writePass%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.writePass))

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SoloGroupStatus
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUserProofs.VM KfSigkill

theorem atLaunch {loaded tid launch lim body sys user ports}
    (stand : Llama2c.LaunchFor engineElf loaded tid launch lim body sys user ports) :
    ChildExitCommitments loaded.external := by
  obtain ⟨exe,choice,_,_,built⟩ := stand.loaded
  obtain ⟨interpreter,eq⟩ := VM.load_eq_build exe _ launch choice tid built
  rw [eq]
  intro id work _ hit
  obtain ⟨t,row,w⟩ := Option.bind_eq_some_iff.mp hit
  obtain rfl := VM.build_only exe _ launch choice tid interpreter id t row
  change (({ current := some id } : KernelData).setTask id _).task? id = some t at row
  rw [task?_setTask,ite_eq_left rfl] at row
  cases row
  cases w

/-- Generated instructions and repairs retain the commitment. A surviving fatal trap
installs the selected group status in the newly queued work. -/
theorem run {loaded tid ports past s u es i} (safe : Llama2c.PrefixSafe loaded tid ports)
    (hist : AdmittedEdges loaded past s) (prior : ∀ e ∈ past, Ladder.exitStatus? e.events = none)
    (owners : SoloOwners tid s.external) (actions : Files.defaultActions s.external)
    (ordinary : tid.toProcessId ≠ .namespaceInit) (old : ChildExitCommitments s.external)
    (step : Engine.step P s (.run i) = .next u es) (alive : Ladder.exitStatus? es = none) :
    ChildExitCommitments u.external := by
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
  · have result : Attempt.run P _ task i = .completed mid ∨ Attempt.run P _ task i = .syscall mid ∨ ∃ f, Attempt.run P _ task i = .trap f mid := .inr (.inr ⟨_,ran⟩)
    obtain rfl := (owners.owner _ _ (TaskAt.lookup task.toTaskAt)).1
    have own := owners.attempt task result
    have lead : Procs.TaskLeaders mid.external := fun id t hit => by
      obtain ⟨rfl,eq⟩ := own.owner id t hit
      exact eq
    obtain ⟨t,hit,phase⟩ := Procs.attempt_trap_phase i task ran
    have eq := Option.some.inj ((TaskAt.lookup ref).symm.trans hit)
    have off : ref.task.process ≠ .namespaceInit := by
      rw [(own.owner _ _ (TaskAt.lookup ref)).2]; exact ordinary
    have groups := (Files.attempt_processes platform i task result).2.1
    obtain ⟨proc,sig,found,rfl,_⟩ := own.liveTrapStaged ref off
      (fun id p row => actions id p (by simpa only [KernelData.process?,groups] using row))
      (eq ▸ phase) (terminalTrapFiles safe hist prior task ref ran) alive edge
    exact (old.setter kept).stage lead found _

open LinuxUserPrelude LinuxUser.Syscalls Walk Procs

theorem cleanupRaw {ctx last : Context} {v : Outcome} {work : Task.ExitWork}
    {clear : Option Bool} {tid : Tid} {task : Task}
    (leader : task.process = tid.toProcessId) (waits : GateWaits ctx.kernel) (old : ChildExitCommitments ctx.kernel) (off : tid ≠ pid1)
    (selected : ctx.kernel.current = some tid) (owner : ctx.kernel.task? tid = some task)
    (phase : task.phase = .exiting work)
    (stage : work.stage = .cleanup) (raw : (Exit.advance work clear).run ctx = .ok (v, last)) :
    ChildExitCommitments last.kernel := by
  have was := old off (work := work) (by rw [owner]; simp [Task.exitWork,phase])
  have refresh : ((ctx.kernel.process? task.process).bind Process.groupExit).getD work.status = work.status := by
    rw [leader]
    change (groupExitOf ctx.kernel tid).getD work.status = _
    rw [was]; rfl
  have memory {k} {next : Task.ExitWork} (edits : MemoryFrame ctx.kernel k)
      (status : next.status = work.status) :
      ChildExitCommitments {k.modifyTask tid (fun t => {t with phase := .exiting next}) with current := none} := by
    cases edits
    exact Src.Copies.changeWork (old.setter (.of_tables rfl rfl)) (status.symm ▸ was)
  unfold Exit.advance at raw
  obtain ⟨caller, _, getId, raw⟩ := run_bind_ok raw
  obtain ⟨rfl, idEq⟩ := run_getCurrent getId
  obtain rfl : tid = caller := Option.some.inj (selected.symm.trans idEq)
  obtain ⟨t, _, getTask, raw⟩ := run_bind_ok raw
  obtain ⟨rfl, row⟩ := run_getCurrentTask getTask
  obtain rfl : task = t := by simpa only [KernelData.currentTask?, selected, Option.bind_some, owner,
    Option.some.injEq] using row
  have raw := Transfers.run_get_bind raw
  rw [stage] at raw
  dsimp only at raw
  cases store : work.childTidStore with
  | some address =>
    rw [store] at raw
    obtain ⟨_, mid, copied, raw⟩ := run_bind_ok raw
    obtain ⟨_, _, changeRow, finish⟩ := run_bind_ok raw
    cases changeRow; cases finish
    exact memory (MemoryFrame.scalar (n := 4) copied) rfl
  | none =>
    rw [store] at raw
    dsimp only at raw
    split at raw
    · obtain ⟨_, _, changeRow, finish⟩ := run_bind_ok raw
      cases changeRow; cases finish
      exact memory (.refl _) refresh
    · obtain ⟨_, mid, cleaned, raw⟩ := run_bind_ok raw
      obtain ⟨_, _, changeRow, finish⟩ := run_bind_ok raw
      cases changeRow; cases finish
      exact memory (MemoryFrame.of_stores (MemoryFrame.exitCleanup_edits waits cleaned)) rfl

theorem cleanup {k : KernelData} {tid task work answers cpu r}
    (current : k.current = some tid) (row : k.task? tid = some task)
    (leader : task.process = tid.toProcessId) (off : tid ≠ pid1)
    (phase : task.phase = .exiting work) (stage : work.stage = .cleanup)
    (waits : GateWaits k) (old : ChildExitCommitments k)
    (ran : runOutcome k answers (advanceExit work) cpu = .ok r) :
    ChildExitCommitments r.kernel := by
  obtain ⟨last,body,eq⟩ := Walk.runOutcome_ok ran
  rw [eq]
  unfold advanceExit at body
  apply KernelFrame.stack_retries (Q := fun _ u => ChildExitCommitments u) _ body
  intro c next out growth ok
  have quiet := growth.quiet
  exact cleanupRaw leader (waits.of_tasks quiet.tasks)
    (old.setter (.of_tables quiet.tasks quiet.processes)) off (quiet.current.trans current)
    (by simpa only [KernelData.task?,quiet.tasks] using row) phase stage ok

theorem stageReply {loaded tid ports past s u es ans t work r}
    (safe : Llama2c.PrefixSafe loaded tid ports) (history : AdmittedEdges loaded past s)
    (live : ∀ e ∈ past, Ladder.exitStatus? e.events = none)
    (old : SoloOwners tid s.external) (modes : SoloModes s.external)
    (clean : NoHiddenCompletions s) (cur : s.external.current = some tid)
    (row : s.external.task? tid = some t) (phase : t.phase = .exiting work)
    (held : ChildExitCommitments s.external) (off : tid ≠ pid1)
    (early : work.stage = .cleanup ∨ work.stage = .release)
    (ran : Syscalls.runOutcome s.external ans (Syscalls.advanceExit work) (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) :
    ChildExitCommitments u.external := by
  have leader := (old.owner _ _ row).2
  rcases early with first | release
  · have waits : GateWaits s.external := fun id t e w f b => ((clean id t f).2.1 e w b).elim
    have out := (soloCleanup cur row waits first ran).1
    rw [(completeSyscall_exits out done_).1]
    exact cleanup cur row leader off phase first waits held ran
  · have noWait : work.wait = none := by simpa only [phase,SoloMode] using modes tid t row
    obtain ⟨out,next⟩ := soloRelease cur row (old.singleton row) phase release noWait
      (soloTerminalFiles safe history live row) ran
    rw [(completeSyscall_exits out done_).1,next]
    apply Src.Copies.changeWork held
    exact held off (work := work) (by rw [row]; simp [Task.exitWork,phase])

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SoloGroupStatus

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUserProofs.VM KfSigkill

def SoloGroupStatusReplies : Prop :=
  ∀ {loaded tid ports pre s ans u es} (call : KernelData.PendingSyscall s.external tid) (r : Syscalls.Result),
    Llama2c.PrefixSafe loaded tid ports → tid.toProcessId ≠ .namespaceInit →
    AdmittedEdges loaded pre s → (∀ e ∈ pre, Ladder.exitStatus? e.events = none) →
    SoloFacts tid s.external → ChildExitCommitments s.external →
    Llama2c.argsOk (Engine.syscallNumber call.entry.context).toNat
      (Engine.syscallArguments call.entry.context) = true →
    s.external.pendingSyscall? tid = some call →
    Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) ans (Engine.cpuInfo P) = .ok r →
    Engine.completeSyscall P s tid r = .next u es → Engine.step P s (.reply ans) = .next u es →
    Ladder.exitStatus? es = none → ChildExitCommitments u.external

theorem soloGroupStatusOfReplies {b req weights run loaded past s} (replies : SoloGroupStatusReplies)
    (launch : runqLaunch gateElf b req weights run loaded) (safe : Llama2c.PrefixConfined engineElf)
    (history : AdmittedEdges loaded past s) (prior : ∀ e ∈ past, Ladder.exitStatus? e.events = none) :
    ChildExitCommitments s.external := by
  have stand := launch.2.1
  have psafe : Llama2c.PrefixSafe loaded run.tid soloPorts := safe _ _ _ _ _ _ _ _ stand
  have ordinary : run.tid.toProcessId ≠ .namespaceInit :=
    fun eq => (Nat.ne_of_gt stand.child.1) (congrArg ProcessId.val eq)
  have walk {j} (rest : List Edge) (tail : AdmittedEdges j rest s)
      (noExit : ∀ e ∈ rest, Ladder.exitStatus? e.events = none) {pre}
      (history : AdmittedEdges loaded pre j) (prior : ∀ e ∈ pre, Ladder.exitStatus? e.events = none)
      (held : ChildExitCommitments j.external) : ChildExitCommitments s.external := by
    induction rest generalizing j pre with
    | nil => exact (show j = s from tail) ▸ held
    | cons e rest ih =>
      obtain ⟨rfl,step,remaining⟩ := tail
      have allowed := noExit e List.mem_cons_self
      obtain ⟨old,modes,actions⟩ := soloFactsAtPrefix launch safe history prior
      have cut := (extend_solo_prefix history prior []).1
      simp only [Ladder.trace,List.append_nil] at cut
      have clean : NoHiddenCompletions e.before := cut ▸ (ProvableZdr.Gate.LinuxLemmas.prefix_state psafe (pre.map Edge.decision)).completions
      apply ih remaining (fun a m => noExit a (List.mem_cons_of_mem _ m))
        (Src.Copies.append_edges
          history (show AdmittedEdges e.before [e] e.after from ⟨rfl,step,rfl⟩))
      · intro x member
        rcases List.mem_append.mp member with before | last
        · exact prior x before
        · exact List.mem_singleton.mp last ▸ allowed
      · cases decision : e.decision with
        | network id ev =>
          rw [decision] at step
          have view := EngineProjection.network_view step
          exact held.setter <| SetterFrame.of_tables (congrArg (fun v : EngineProjection.EngineSocketView => v.machine.external.tasks) view)
            (congrArg (fun v : EngineProjection.EngineSocketView => v.machine.external.processes) view)
        | trigger id ans =>
          rw [decision] at step
          rcases VM.engine_trigger_every P e.before id ans with rejected | ⟨_,_,_,_,_,_,_,accepted,_⟩
          · rw [step] at rejected; contradiction
          · obtain ⟨eq,_⟩ := Step.Result.next.inj (step.symm.trans accepted)
            rw [eq]; exact held
        | externalPipeEnd _ => external_pipe_end
        | reapExternal pid =>
          rw [decision] at step
          simp only [Engine.step] at step
          split at step <;> try contradiction
          split at step <;> try contradiction
          rename_i next reaped
          obtain ⟨eq,_⟩ := Step.Result.next.inj step
          rw [← eq]
          unfold KernelData.reapExternal at reaped
          simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at reaped
          obtain ⟨p,lookup,_,dead,rfl⟩ := reaped
          intro id work child hit
          have view := congrArg (fun obs => obs.bind fun v => v.2.1) (reap_task_signalView e.before.external pid id)
          have prev : (e.before.external.task? id).bind Task.exitWork = some work :=
            (by simp only [Option.bind_map,Function.comp_def,taskSignalView] at view; exact view.symm.trans hit)
          obtain ⟨task,row,_⟩ := Option.bind_eq_some_iff.mp prev
          obtain rfl := (old.owner _ _ row).1
          obtain ⟨proc,group,live⟩ := old.group _ row
          have different : run.tid.toProcessId ≠ pid := by
            intro eq
            subst pid
            cases Option.some.inj (lookup.symm.trans group)
            simp [live,guard] at dead
          change (((e.before.external.reapProcess pid).process? run.tid.toProcessId).bind Process.groupExit) = _
          have offCmp : compare pid run.tid.toProcessId ≠ .eq := fun eq => different (Std.LawfulEqCmp.eq_of_compare eq).symm
          simp only [KernelData.reapProcess,KernelData.process?,Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_erase,offCmp,ite_false]
          exact held child prev
        | run i =>
          exact SoloGroupStatus.run psafe history prior old actions ordinary held (decision ▸ step) allowed
        | resume id ans =>
          rw [decision,noSoloResume psafe history prior] at step
          contradiction
        | schedule id =>
          rw [decision] at step
          cases atTask : e.before.external.task? id with
          | none => rw [VM.engine_schedule_absent atTask] at step; contradiction
          | some t =>
            cases (old.owner _ _ atTask).1
            rcases (soloSchedule old modes clean step).1 with eq | eq <;> rw [eq] <;> exact held
        | reply ans =>
          rw [decision] at step
          rcases soloReplyCases old modes ordinary clean step allowed with ⟨call,r,found,ran,done_⟩ |
              ⟨t,work,r,sel,row,ex,early,ran,done_⟩
          · have ok := (pending_at_prefix stand history prior call).1
            exact replies call r psafe ordinary history prior ⟨old,modes,actions⟩ held ok found ran done_ step allowed
          · exact SoloGroupStatus.stageReply psafe history prior old modes clean sel row ex held (fun eq => ordinary (eq ▸ rfl)) early ran done_
  exact walk past history prior (pre := []) rfl (by simp) (SoloGroupStatus.atLaunch stand)

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SoloGroupStatus
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUserProofs.VM LinuxUser.Syscalls KfSigkill
abbrev SoloRawG (tid : Tid) (k : KernelData) := SoloRaw tid k ∧ ChildExitCommitments k
theorem SoloRawG.quiet {tid k u} (h : SoloRawG tid k) (q : Quiet k u) : SoloRawG tid u :=
  ⟨h.1.quiet q,h.2.setter (.of_tables q.tasks q.processes)⟩
theorem SoloRawG.current {tid k} (h : SoloRawG tid k) (sel : Option Tid) : SoloRawG tid {k with current := sel} :=
  ⟨⟨⟨⟨h.1.1.1.owner,h.1.1.1.group⟩,h.1.1.2.1,h.1.1.2.2⟩,h.1.2⟩,h.2⟩

private theorem emptyCommitments {k : KernelData} (gone : k.tasks.isEmpty = true) : ChildExitCommitments k := by
  intro id work child hit
  have absent : k.task? id = none := Std.TreeMap.getElem?_of_isEmpty gone
  simp [absent] at hit

theorem soloAdvanceG {tid work clear} {ctx last : Context} {out task}
    (h : SoloRawG tid ctx.kernel) (ordinary : tid.toProcessId ≠ .namespaceInit)
    (cur : ctx.kernel.current = some tid) (row : ctx.kernel.task? tid = some task)
    (phase : task.phase = .exiting work)
    (ran : (Exit.advance work clear).run ctx = .ok (out,last)) : SoloRawG tid last.kernel := by
  refine ⟨soloAdvanceRaw h.1 ordinary cur row phase ran,?_⟩
  have wait : work.wait = none := by simpa only [phase,SoloMode] using h.1.1.2.1 tid task row
  cases stage : work.stage with
  | cleanup =>
    have waits : GateWaits ctx.kernel := by
      intro id t entry wt hit blocked
      have mode := h.1.1.2.1 id t hit
      simp only [blocked,SoloMode] at mode
    exact cleanupRaw (h.1.1.1.owner _ _ row).2 waits h.2 (fun eq => ordinary (eq ▸ rfl)) cur row phase stage ran
  | release =>
    let k := ctx.kernel
    let base := finishExitStage k tid work .notify
    let marked := {task with phase := .exiting {work with stage := .notify}}
    have one := h.1.1.1.singleton row
    have rows : base.tasks.toList = [(tid,marked)] :=
      Src.Copies.aloneModify k tid task _ row one
    have released : base.releaseDeparted [task] = .ok base :=
      releaseDeparted_terminal (by simp [rows,marked,Task.holdsResources,Task.exitWork])
    have raw := exit_release_run k tid task work clear ctx.answers ctx.events ctx.failedGrowths ctx.cpu cur row stage
    rw [released] at raw
    dsimp only at raw
    rw [LinuxUser.Syscalls.setReleased_run] at raw
    dsimp only [Except.map] at raw
    rw [raw] at ran
    cases ran
    apply Src.Copies.changeWork h.2
    exact h.2 (fun eq => ordinary (eq ▸ rfl)) (work := work) (by rw [row]; simp [Task.exitWork,phase])
  | notify =>
    obtain ⟨proc,group,_⟩ := h.1.1.1.group task row
    have pid := (h.1.1.1.owner _ _ row).2
    have group : ctx.kernel.process? task.process = some proc := pid ▸ group
    let retired := retireExitTask ctx.kernel tid task.process
    have empty := Src.Copies.retired_empty
      ctx.kernel tid task row (h.1.1.1.singleton row)
    obtain ⟨f,_,lookup⟩ := Src.Copies.ProcessesKept.retire
      ctx.kernel tid task.process task.process
    have entry : retired.process? task.process = some (f proc) := by rw [lookup,group]; rfl
    obtain ⟨adopted,q,reparent,gone,found,_,_,_⟩ := reparent_last_ordinary retired tid task (f proc)
      ctx empty entry (by simp [ProcessId.requireNotGlobalInit,pid,ordinary])
      (fun bad => (ordinary (pid ▸ bad)).elim)
    have list : adopted.tasks.toList = [] := List.isEmpty_iff.mp ((Std.TreeMap.isEmpty_toList).trans gone)
    have check : ((lx_checkInitExit%) adopted task.process).run ctx = .ok ((),ctx) := by
      run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
        `LinuxUser.Syscalls.Exit `LinuxUser.Syscalls.Exit.checkInitExit))))
      simp [ProcessId.requireNotGlobalInit,pid,ordinary]; rfl
    have currentTask : ctx.kernel.currentTask? = some task := by simp [KernelData.currentTask?,cur,row]
    apply emptyCommitments (k := last.kernel)
    simp only [Exit.advance,getCurrent,getCurrentTask,cur,currentTask,stage,
      StateT.run_bind,StateT.run_get,pure_bind,StateT.run_pure] at ran
    simp only [retired,retireExitTask] at reparent
    rw [reparent] at ran
    simp only [bind,Except.bind,list,List.any_nil,Bool.false_eq_true,ite_false] at ran
    simp only [StateT.bind,StateT.run] at check ran
    rw [check] at ran
    simp only [bind,Except.bind,found,finishProcess_last adopted _ q _ _ found gone] at ran
    cases parent : q.parentThread.isSome <;> simp only [parent,Bool.false_eq_true,ite_false,ite_true] at ran
    · cases ep : q.externalParent.isNone <;> rw [ep] at ran <;> cases ran <;> exact gone
    · cases ran

/-- Composed exit stages preserve the committed status. -/
theorem soloRunStagesG {tid} (ordinary : tid.toProcessId ≠ .namespaceInit) (who stages clear) :
    Files.WriteActions.KernelKeeps (SoloRawG tid) (Exit.runStages who stages clear) := by
  intro ctx last v h ran
  unfold Exit.runStages at ran
  obtain ⟨_,mid,looped,tail⟩ := run_bind_ok ran
  cases tail
  refine Walk.loop_kept _ _ (fun due _ c l v inv body => ?_) h looped
  have action := Transfers.run_get_bind body
  try dsimp only at action
  split at action
  · rename_i work picked
    split at action
    · obtain ⟨_,c1,set,rest⟩ := run_bind_ok action
      cases set
      obtain ⟨_,c2,advanced,finish⟩ := run_bind_ok rest
      cases finish
      obtain ⟨t,row,exiting⟩ := Option.bind_eq_some_iff.mp picked
      have phase : t.phase = .exiting work := by
        unfold Task.exitWork at exiting
        split at exiting
        · cases exiting; assumption
        · contradiction
      obtain rfl := (inv.1.1.1.owner who t row).1
      exact soloAdvanceG (ctx := {c with kernel := {c.kernel with current := some who}})
        (inv.current _) ordinary rfl row phase advanced
    · cases action; exact inv
  · cases action; exact inv

/-- Group commitment stages only members in the source table, none of them `.starting`. -/
private theorem soloCommitG {tid pid status} :
    Files.WriteActions.KernelKeeps (SoloRawG tid)
      ((lx_commitGroup%) pid status) := by
  intro ctx last members h ran
  refine ⟨Src.Copies.soloCommit h.1 ran,?_⟩
  rw [Files.commit_group_eq] at ran
  simp only [StateT.run_bind,StateT.run_get,pure_bind] at ran
  cases chosen : ctx.kernel.process? pid with
  | none => rw [chosen] at ran; contradiction
  | some group =>
    rw [chosen] at ran
    cases ran
    apply h.2.stage _ chosen
    intro id t row
    obtain ⟨rfl,eq⟩ := h.1.1.1.owner _ _ row
    exact eq

theorem soloFatalG {tid} (ordinary : tid.toProcessId ≠ .namespaceInit) (pid status) :
    Files.WriteActions.KernelKeeps (SoloRawG tid) (Exit.fatal pid status) := by
  unfold Exit.fatal
  dsimp +zetaHave only
  refine Files.WriteActions.KernelKeeps.seq (Procs.action_read Walk.Reads.getState) (fun _ => ?_)
  rw [Files.check_init_exit_eq]
  refine Files.WriteActions.KernelKeeps.seq (Procs.action_read (Execs.reads_liftRequire _)) (fun _ => ?_)
  refine Files.WriteActions.KernelKeeps.seq soloCommitG (fun members => ?_)
  refine Files.WriteActions.KernelKeeps.seq (Procs.action_read Walk.Reads.getState) (fun _ => ?_)
  refine Files.WriteActions.KernelKeeps.seq (fun h ran => ?_) (fun _ => ?_)
  · cases ran; exact SoloRawG.current h none
  · split
    · refine Files.WriteActions.KernelKeeps.seq ?_ (fun _ => Files.WriteActions.KernelKeeps.ret _)
      intro c last v h ran
      apply Walk.loop_kept _ _ _ h ran
      intro x _ _ _ _
      apply Files.WriteActions.KernelKeeps.seq (soloRunStagesG ordinary _ _ _)
      intro _; exact Files.WriteActions.KernelKeeps.ret _
    · exact Files.WriteActions.KernelKeeps.ret _

private theorem soloGroupG {tid} {ctx last : Context} {status out} (h : SoloRawG tid ctx.kernel)
    (ordinary : tid.toProcessId ≠ .namespaceInit) (body : (Exit.group status).run ctx = .ok (out,last)) :
    SoloRawG tid last.kernel ∧ out = .exits := by
  unfold Exit.group at body
  obtain ⟨who,c1,getId,afterId⟩ := run_bind_ok body
  obtain ⟨same,sel⟩ := run_getCurrent getId
  subst c1
  obtain ⟨task,c2,getTask,afterTask⟩ := run_bind_ok afterId
  obtain ⟨same,atTask⟩ := run_getCurrentTask getTask
  subst c2
  have read := Transfers.run_get_bind afterTask
  try dsimp only at read
  obtain ⟨_,c3,checked,afterCheck⟩ := run_bind_ok read
  rw [Files.check_init_exit_eq] at checked
  cases permitted : task.process.requireNotGlobalInit ctx.kernel.hostFacts.nestedPidNamespace with
  | error err => rw [permitted] at checked; contradiction
  | ok v =>
    simp only [permitted,liftRequire] at checked
    cases checked
    obtain ⟨members,c4,commit,afterCommit⟩ := run_bind_ok afterCheck
    have marked : SoloRawG tid c4.kernel := soloCommitG h commit
    have unguarded := Walk.run_unless afterCommit
    obtain ⟨yield,c5,readYield,afterYield⟩ := run_bind_ok unguarded
    -- lean-x86: exit_group reads an `Exit.YieldChoice`, then an `Exit.LastHolderChoice`.
    have kept := Walk.Reads.yieldChoice readYield
    split at afterYield
    · obtain ⟨_,_,set,done_⟩ := run_bind_ok afterYield
      cases set; cases done_
      exact ⟨(kept ▸ marked : SoloRawG tid c5.kernel).current none,rfl⟩
    · have k := Transfers.run_get_bind afterYield
      try dsimp only at k
      obtain ⟨choice,c6,answer,rest⟩ := run_bind_ok k
      have same := Walk.Reads.lastHolder _ _ answer
      have finish {clear : Option Bool} {f : Tid × Task → PUnit → SysM (ForInStep PUnit)}
          {c l : Context} {o : Outcome} (prior : SoloRawG tid c.kernel)
          (each : ∀ x r, Files.WriteActions.KernelKeeps (SoloRawG tid) (f x r))
          (ran : (do
            Exit.runStages who [.cleanup,.release,.notify] clear
            forIn c5.kernel.tasks.toList PUnit.unit f
            pure Outcome.exits).run c = .ok (o,l)) : SoloRawG tid l.kernel ∧ o = .exits := by
        obtain ⟨_,c7,staged,afterStage⟩ := run_bind_ok ran
        have alive := soloRunStagesG ordinary _ _ _ prior staged
        obtain ⟨_,c8,looped,tail⟩ := run_bind_ok afterStage
        cases tail
        exact ⟨Walk.loop_kept _ _ (fun x _ _ _ _ => each x ⟨⟩) alive looped,rfl⟩
      obtain ⟨holder, admitted⟩ := choice
      try dsimp only at rest
      apply finish (same ▸ kept ▸ marked) _ rest
      intro x r
      split
      · apply Files.WriteActions.KernelKeeps.seq (soloRunStagesG ordinary _ _ _)
        intro _; exact Files.WriteActions.KernelKeeps.ret _
      · exact Files.WriteActions.KernelKeeps.ret _

set_option maxHeartbeats 600000 in
theorem soloExitGroupG {tid k raw ans cpu r} (h : SoloRawG tid k) (ordinary : tid.toProcessId ≠ .namespaceInit)
    (ran : Syscalls.execute k 231 raw ans cpu = .ok r) : SoloRawG tid r.kernel ∧ r.outcome = .exits := by
  apply Walk.dispatch_rel (handler := fun a => growingStacks (Exit.group (a.arg1.setWidth 32)))
    (R := SoloRawG tid) (post := (· = .exits)) rfl _ SoloRawG.quiet ran
  intro last out body
  apply KernelFrame.stack_retries (Q := fun out k => SoloRawG tid k ∧ out = .exits) _ body
  intro c l v grows actual
  exact soloGroupG (h.quiet grows.quiet) ordinary actual

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SoloGroupStatus

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SoloGroupStatus.IO
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUser.Syscalls
open LinuxUser.Syscalls.Files Walk

abbrev Commitments (_tid : Tid) (k : KernelData) := ChildExitCommitments k

theorem Commitments.quiet {tid k u} (h : Commitments tid k) (q : Quiet k u) : Commitments tid u :=
  h.setter (.of_tables q.tasks q.processes)

theorem Commitments.memory {tid k u} (h : Commitments tid k) (m : Procs.MemoryFrame k u) : Commitments tid u := by
  cases m
  exact h

theorem modifyPhase {k} (old : ChildExitCommitments k) (id : Tid) (f : Task → Task)
    (phase : ∀ t, (f t).phase = t.phase) : ChildExitCommitments (k.modifyTask id f) := by
  apply old.frame (u := k.modifyTask id f) _ (fun _ => rfl)
  intro q
  rw [task?_modifyTask]
  split
  · subst q
    cases h : k.task? id <;> simp [Task.exitWork,phase,h]
  · rfl

theorem Commitments.block {tid} (w : Wait) :
    Files.WriteActions.KernelKeeps (Commitments tid) (Syscalls.block w) := by
  intro c last out held ran
  obtain ⟨_,id,t,e,_,row,phase,eq⟩ := Contracts.Attempt.block_run_frame ran
  rw [eq]
  apply held.frame (u := c.kernel.setTask id {t with phase := .blocked e w}) _ (fun _ => rfl)
  intro q
  rw [task?_setTask]
  split
  · subst q
    simp [row,Task.exitWork,phase]
  · rfl

abbrev Keeps (tid : Tid) {α : Type} (op : SysM α) := Files.WriteActions.KernelKeeps (Commitments tid) op

variable {tid : Tid} {k : KernelData}

theorem loop {α β : Type} (xs : List α) (z : β) (f : α → β → SysM (ForInStep β))
    (each : ∀ x a, Keeps tid (f x a)) : Keeps tid (forIn xs z f) := by
  induction xs generalizing z with
  | nil => exact Files.WriteActions.KernelKeeps.ret _
  | cons x xs ih =>
    rw [List.forIn_cons]
    apply Files.WriteActions.KernelKeeps.seq (each x z)
    rintro (_ | _) <;> first | exact Files.WriteActions.KernelKeeps.ret _ | exact ih _

theorem range {β : Type} (r : Std.Legacy.Range) (z : β) (f : Nat → β → SysM (ForInStep β))
    (each : ∀ i a, Keeps tid (f i a)) : Keeps tid (forIn r z f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact loop _ z f each

macro "status_io_step" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact Procs.action_read Walk.Reads.getState
  | with_reducible exact Procs.action_read Walk.Reads.task
  | with_reducible exact Procs.action_read Walk.Reads.answer
  | with_reducible apply Files.WriteActions.KernelKeeps.ret
  | with_reducible apply Files.WriteActions.KernelKeeps.stop
  | with_reducible apply Files.WriteActions.KernelKeeps.branch
  | with_reducible refine Files.WriteActions.KernelKeeps.seq ?_ (fun _ => ?_)
  | with_reducible refine loop _ _ _ (fun _ _ => ?_)
  | with_reducible refine range _ _ _ (fun _ _ => ?_)
  | split)

theorem map {α β} (f : α → β) {a : SysM α} (kept : Keeps tid a) :
    Keeps tid (f <$> a) := by
  intro ctx last out h ran
  rw [StateT.run_map] at ran
  cases one : a.run ctx with
  | error => rw [one] at ran; cases ran
  | ok pair =>
    obtain ⟨v, mid⟩ := pair
    rw [one] at ran
    cases ran
    exact kept h one

private theorem deviceGap (call : String) (metadata : FileMetadata) :
    Keeps tid (gapOnDeviceNodeOrDevtmpfsFile call metadata) := by
  unfold gapOnDeviceNodeOrDevtmpfsFile deviceNodeGap
  repeat' status_io_step

/-- The `O_DIRECT` gap check (lean-x86) only reads the description. -/
private theorem directGap {kernel : KernelData} {table : FileTable} (call : String)
    (file : FileContext kernel table) : Keeps tid (gapOnDirectTransfer call file) := by
  unfold gapOnDirectTransfer
  repeat' status_io_step

private theorem readChoice (call : String) (position : TransferPosition) (k : KernelData)
    (context : ReadTransferContext) (regular : Option (ReadRegularContext k context)) :
    Keeps tid (readTransferChoice call position k context regular) := by
  unfold readTransferChoice
  repeat' status_io_step

private theorem readEffect {table : FileTable} (s : Commitments tid k)
    (context : Read.FileTarget.Context k table) (choice : Read.FileTarget.Choice k context) :
    Keeps tid (Read.effect k (.file context) choice) := by
  unfold Read.effect
  dsimp only
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Files.Read.Targets `LinuxUser.Syscalls.Files.Read.FileTarget.effect))))
  repeat' first
    | (apply Files.WriteActions.KernelKeeps.effect; exact Commitments.quiet s (Quiet.offset_after (Quiet.copy (by assumption)) context.openFilePresent _))
    | (apply Files.WriteActions.KernelKeeps.effect; exact Commitments.quiet s (Quiet.copy (by assumption)))
    | status_io_step

theorem readFile {table : FileTable} (s : Commitments tid k)
    (d : DescriptorContext k table) (space : AddressSpace) (buffer count : BitVec 64) :
    Keeps tid (Read.executeFile d space buffer count) := by
  unfold Read.executeFile ReadRegularContext.checkDestination
  repeat' first
    | with_reducible apply map
    | with_reducible apply readEffect s
    | with_reducible apply deviceGap
    | with_reducible apply directGap
    | with_reducible apply readChoice
    | with_reducible apply Procs.action_read (Reads.access ..)
    | status_io_step

theorem iovecsAccess (a : AddressSpace.Access) (buffers : List Iovec) (count : Nat) :
    Keeps tid (checkIovecsAccess a buffers count) := by
  induction buffers generalizing count with
  | nil => exact Files.WriteActions.KernelKeeps.ret _
  | cons buffer rest ih =>
    cases count with
    | zero => exact Files.WriteActions.KernelKeeps.ret _
    | succ n =>
      simp only [checkIovecsAccess]
      repeat' first | with_reducible apply Procs.action_read (Reads.access ..) | with_reducible apply ih | status_io_step

private theorem readvChoice {table : FileTable} (context : Readv.Context k table)
    (regular : Option (ReadIovecRegularContext k context.toTransfer)) :
    Keeps tid (Readv.Choice.read k context regular) := by
  unfold Readv.Choice.read
  repeat' status_io_step

private theorem readvEffect {table : FileTable} (s : Commitments tid k)
    (context : Readv.Context k table) (choice : Readv.Choice k context) :
    Keeps tid (Readv.effect k context choice) := by
  unfold Readv.effect
  repeat' first
    | (apply Files.WriteActions.KernelKeeps.effect; exact Commitments.quiet s (Quiet.offset_after (Quiet.iovecs (by assumption)) context.openFilePresent _))
    | (apply Files.WriteActions.KernelKeeps.effect; exact Commitments.quiet s (Quiet.iovecs (by assumption)))
    | status_io_step

theorem readvFile {table : FileTable} (s : Commitments tid k)
    (d : DescriptorContext k table) (space : AddressSpace) (vector : BitVec 64) (count : BitVec 32) :
    Keeps tid (Readv.executeFile d space vector count) := by
  unfold Readv.executeFile ReadIovecRegularContext.checkDestination
  repeat' first
    | with_reducible apply readvEffect s
    | with_reducible apply Procs.action_read (Reads.importIovecs ..)
    | with_reducible apply deviceGap
    | with_reducible apply directGap
    | with_reducible apply iovecsAccess
    | with_reducible apply readvChoice
    | status_io_step

/-- One copy-out (`writeUserBytesEnd`, lean-x86), complete or faulted part way. -/
private theorem ended (address : BitVec 64) (bytes : List UInt8) (n : Nat) (full : Bool) :
    Keeps tid (writeUserBytesEnd address bytes n full) := by
  intro c last ok h ran
  exact Commitments.memory h (Procs.MemoryFrame.writeEnd ran)

private theorem scatterCount (buffers : List UserBuffer) (bytes : List UInt8) (count : Nat) :
    Keeps tid (LinuxUser.Syscalls.Files.scatterWithCount buffers bytes count) := by
  unfold LinuxUser.Syscalls.Files.scatterWithCount
  repeat' first | with_reducible apply ended | status_io_step

/-- The pipe read pass's reply count, its bound, and the discarded copy (lean-x86). -/
private theorem replyCount : Keeps tid readCount := by
  unfold readCount
  repeat' status_io_step

private theorem drop {α : Type} {op : SysM α} (kept : Keeps tid op) : Keeps tid (discard op) := by
  show Keeps tid (op >>= fun _ => pure PUnit.unit)
  repeat' first | exact kept | status_io_step

private theorem chosen (available count : Nat) : Keeps tid (Pipe.ReadChoice.ofCount available count) := by
  unfold Pipe.ReadChoice.ofCount
  repeat' status_io_step

theorem pipeOf (id : PipeId) : Keeps tid
    ((lx_pipeOf%) id) := by
  apply Procs.action_read
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.pipeOf))))
  repeat' reads_step

theorem setPipe (id : PipeId) (p : LinuxUser.Pipe) : Keeps tid
    ((lx_setPipe%) id p) := by
  rintro _ _ _ h ⟨⟩; exact Commitments.quiet h Quiet.same

theorem notifyReaders (id : PipeId) : Keeps tid
    ((lx_notifyReaders%) id) := by
  rintro _ _ _ h ⟨⟩; exact Commitments.quiet h (Quiet.notifyPipeReaders ..)

theorem notifyWriters (id : PipeId) : Keeps tid
    ((lx_notifyWriters%) id) := by
  rintro _ _ _ h ⟨⟩; exact Commitments.quiet h (Quiet.notifyPipeWriters ..)

private theorem readPass (f : OpenFileId) (opened : OpenFile) (id : PipeId) (bs : List UserBuffer) (n : Nat) (first : Bool) :
    Keeps tid ((lx_readPass%) f opened id bs n first) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.readPass))))
  repeat' first
    | with_reducible apply pipeOf
    | with_reducible exact replyCount
    | with_reducible apply drop
    | with_reducible apply chosen
    | with_reducible apply scatterCount
    | with_reducible apply setPipe
    | with_reducible apply notifyReaders
    | with_reducible apply notifyWriters
    | with_reducible apply Commitments.block
    | status_io_step

private theorem readIterator (f : OpenFileId) (opened : OpenFile) (id : PipeId) (bs : List UserBuffer) (n : Nat) :
    Keeps tid ((lx_readIterator%) f opened id bs n) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.readIterator))))
  repeat' first | with_reducible apply readPass | with_reducible apply pipeOf | status_io_step

theorem pipeScalar (f : OpenFileId) (opened : OpenFile) (id : PipeId) (buf n : BitVec 64) :
    Keeps tid (Pipe.read f opened id buf n) := by
  unfold Pipe.read
  apply readIterator

theorem pipeVector (f : OpenFileId) (opened : OpenFile) (id : PipeId) (buf : BitVec 64) (n : BitVec 32) :
    Keeps tid (Pipe.vector f opened id buf n false) := by
  unfold Pipe.vector
  simp only [Bool.false_eq_true, ite_false]
  repeat' first | with_reducible apply readIterator | with_reducible apply Procs.action_read (Reads.importIovecs ..) | status_io_step

private theorem transferRows {ctx : Context} {table : FileTable} (cur : ctx.kernel.current = some tid)
    (files : SoloFileRows tid ctx.kernel) (found : ctx.kernel.currentFileTable? = some table)
    (d : DescriptorContext ctx.kernel table) :
    (∃ p, d.openFile.target = .pipe p) ∨ ∃ i, d.openFile.target = .file i := by
  simp only [KernelData.currentFileTable?,KernelData.currentTask?,cur,Option.bind_some,
    Option.bind_eq_some_iff] at found
  obtain ⟨_,row,tableAt⟩ := found
  exact files row tableAt d.descriptorPresent d.openFilePresent

private theorem readBody (args : Read.Arguments) {ctx last : Context} {out}
    (h : Commitments tid ctx.kernel) (files : SoloFileRows tid ctx.kernel) (cur : ctx.kernel.current = some tid)
    (ran : (Read.execute args).run ctx = .ok (out,last)) : Commitments tid last.kernel := by
  unfold Read.execute at ran
  have ran := Transfers.run_get_bind ran
  dsimp only at ran
  obtain ⟨table,space,d,mid,found,same,ran⟩ := Transfers.front ran
  cases d <;> dsimp only at ran
  · cases ran; exact same ▸ h
  · rename_i d
    obtain ⟨checked,c,test,tail⟩ := run_bind_ok ran
    have eq : c.kernel = ctx.kernel := (Transfers.checkedRead _ _ _ _ test).trans same
    have after : Commitments tid c.kernel := eq ▸ h
    cases checked <;> dsimp only at tail
    · cases tail; exact after
    · have kinds := transferRows cur files found d
      simp only [pure_bind] at tail
      unfold FileOperations.read at tail
      split at tail <;> first
        | exact readFile h d _ _ _ after tail
        | exact pipeScalar _ _ _ _ _ after tail
        | (rename_i target; rcases kinds with ⟨_,hp⟩ | ⟨_,hf⟩ <;> simp_all only [reduceCtorEq])

private theorem readvBody (args : Readv.Arguments) {ctx last : Context} {out}
    (h : Commitments tid ctx.kernel) (files : SoloFileRows tid ctx.kernel) (cur : ctx.kernel.current = some tid)
    (ran : (Readv.execute args).run ctx = .ok (out,last)) : Commitments tid last.kernel := by
  unfold Readv.execute at ran
  have ran := Transfers.run_get_bind ran
  dsimp only at ran
  obtain ⟨table,space,d,mid,found,same,ran⟩ := Transfers.front ran
  cases d <;> dsimp only at ran
  · cases ran; exact same ▸ h
  · rename_i d
    obtain ⟨checked,c,test,tail⟩ := run_bind_ok ran
    have eq : c.kernel = ctx.kernel := (Transfers.checkedReadVector _ _ test).trans same
    have after : Commitments tid c.kernel := eq ▸ h
    cases checked <;> dsimp only at tail
    · cases tail; exact after
    · have kinds := transferRows cur files found d
      unfold FileOperations.readv at tail
      split at tail <;> first
        | exact map _ (readvFile h d _ _ _) after tail
        | exact pipeVector _ _ _ _ _ after tail
        | (rename_i target; rcases kinds with ⟨_,hp⟩ | ⟨_,hf⟩ <;> simp_all only [reduceCtorEq])

set_option maxHeartbeats 700000 in
theorem readReplyG {tid k nr raw ans cpu r} (h : Commitments tid k) (files : SoloFileRows tid k)
    (cur : k.current = some tid) (number : nr = 0 ∨ nr = 19)
    (ran : Syscalls.execute k nr raw ans cpu = .ok r) : Commitments tid r.kernel := by
  rcases number with rfl | rfl
  · apply (Walk.dispatch_rel (handler := fun a => growingStacks (Read.execute (.decode a)))
      (R := Commitments tid) (post := fun _ => True) rfl _ Commitments.quiet ran).1
    intro last out body
    apply KernelFrame.stack_retries (Q := fun out u => Commitments tid u ∧ True) _ body
    intro c last v grows inner
    exact ⟨readBody _ (h.quiet grows.quiet) (files.quiet grows.quiet) (grows.quiet.current.trans cur) inner,trivial⟩
  · apply (Walk.dispatch_rel (handler := fun a => growingStacks (Readv.execute (.decode a)))
      (R := Commitments tid) (post := fun _ => True) rfl _ Commitments.quiet ran).1
    intro last out body
    apply KernelFrame.stack_retries (Q := fun out u => Commitments tid u ∧ True) _ body
    intro c last v grows inner
    exact ⟨readvBody _ (h.quiet grows.quiet) (files.quiet grows.quiet) (grows.quiet.current.trans cur) inner,trivial⟩

private theorem pipeSignal {tid} (ordinary : tid.toProcessId ≠ .namespaceInit) (target : Tid) (receiver : Task) :
    Files.WriteActions.KernelKeeps (SoloRawG tid) (Tkill.send target receiver Signal.SIGPIPE Signal.SI_USER) := by
  intro c last out old ran
  unfold Tkill.send at ran
  obtain ⟨delivery,mid,prep,tail⟩ := run_bind_ok ran
  have eq := io_prepare_kernel (Or.inl rfl) target receiver Signal.SI_USER c mid delivery prep
  have base : SoloRawG tid mid.kernel := eq ▸ old
  cases delivery with
  | dropped => cases tail; exact base
  | queued info =>
    obtain ⟨_,next,queued,done_⟩ := run_bind_ok tail
    cases done_; cases queued
    refine ⟨⟨⟨base.1.1.1.modifyTask target _ (fun _ => rfl),base.1.1.2.1.modify target _ (fun _ ok => ok),base.1.1.2.2⟩,?_⟩,
      modifyPhase base.2 target _ (fun _ => rfl)⟩
    intro t tab fd slot f row atTable desc hit
    rw [task?_modifyTask] at row
    split at row
    · subst target
      obtain ⟨before,found,rfl⟩ := Option.map_eq_some_iff.mp row
      exact base.1.2 found atTable desc hit
    · exact base.1.2 row atTable desc hit
  | fatal =>
    obtain ⟨caller,next,read,fatal⟩ := run_bind_ok tail
    obtain ⟨rfl,_⟩ := run_getCurrentTask read
    exact soloFatalG ordinary _ _ base fatal

private theorem notifyAfter (id : PipeId) (first : Bool) : Keeps tid
    ((lx_notifyAfterWrite%) id first) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.notifyAfterWrite))))
  repeat' first | with_reducible apply notifyReaders | with_reducible apply notifyWriters | status_io_step

private theorem readBuffers (buffers : List UserBuffer) (n : Nat) (fault : Option Nat) :
    Keeps tid (LinuxUser.Syscalls.Files.readBuffers buffers n fault) := by
  unfold LinuxUser.Syscalls.Files.readBuffers
  repeat' first | with_reducible apply Procs.action_read (Reads.access ..) | with_reducible exact Procs.action_read Reads.space | status_io_step

private theorem pipeReadState (id : PipeId) : Reads
    ((lx_pipeOf%) id) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.pipeOf))))
  repeat' reads_step

private theorem discardAnswer : Keeps tid (discard readAnswer) := by
  rintro ⟨k,ans,events,failed,cpu⟩ _ _ h ran
  cases ans <;> cases ran; exact h

private theorem peeked (count : Nat) : Keeps tid (peekAnswers count) := by
  unfold peekAnswers
  repeat' status_io_step

/-- The write pass's failure choice (lean-x86): the reply's chunk and errno, read ahead. -/
private theorem writeChoice (chunks : Nat) : Keeps tid (Pipe.WriteChoice.read chunks) := by
  unfold Pipe.WriteChoice.read
  repeat' first | with_reducible exact peeked _ | with_reducible exact discardAnswer | status_io_step

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1200000 in
private theorem writePass {tid} (ordinary : tid.toProcessId ≠ .namespaceInit) (file opened id bs n written first)
    {c last : Context} {out} (h : SoloRawG tid c.kernel)
    (ran : ((lx_writePass%)
      file opened id bs n written first).run c = .ok (out,last)) : Commitments tid last.kernel := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.writePass)) at $(Lean.mkIdent `ran):ident))
  obtain ⟨pipe,mid,got,rest⟩ := run_bind_ok ran
  have base : SoloRawG tid mid.kernel := pipeReadState id got ▸ h
  have tail := Transfers.run_get_bind rest
  change (ite ((!mid.kernel.pipeHasReader id) = true) _ _ : SysM Outcome).run mid = .ok (out,last) at tail
  by_cases missing : (!mid.kernel.pipeHasReader id) = true
  · rw [ite_eq_left missing] at tail
    obtain ⟨who,c1,select,afterSelection⟩ := run_bind_ok tail
    obtain ⟨sameSelection,_⟩ := run_getCurrent select
    subst c1
    obtain ⟨task,c2,read,afterTask⟩ := run_bind_ok afterSelection
    obtain ⟨sameTask,_⟩ := run_getCurrentTask read
    subst c2
    obtain ⟨sent,c3,signal,afterSignal⟩ := run_bind_ok afterTask
    have after := pipeSignal ordinary who task base signal
    obtain ⟨_,c4,notify,finish⟩ := run_bind_ok afterSignal
    have held := notifyAfter (tid := tid) id first after.2 notify
    split at finish <;> cases finish <;> exact held
  · rw [ite_eq_right missing] at tail
    have keep : ∀ {α} {op : SysM α} {v}, Keeps tid op → op.run mid = .ok (v,last) → Commitments tid last.kernel :=
      fun kept acted => kept base.2 acted
    apply keep _ tail
    repeat' first
      | with_reducible apply readBuffers
      | with_reducible apply setPipe
      | with_reducible apply notifyAfter
      | with_reducible apply notifyReaders
      | with_reducible apply Commitments.block
      | with_reducible exact discardAnswer
      | with_reducible apply writeChoice
      | status_io_step

private theorem writeScalar {tid} (ordinary : tid.toProcessId ≠ .namespaceInit) (file opened id buf n)
    {c last : Context} {out} (h : SoloRawG tid c.kernel) (ran : (Pipe.write file opened id buf n).run c = .ok (out,last)) :
    Commitments tid last.kernel := by
  unfold Pipe.write at ran
  dsimp +zetaHave only at ran
  split at ran
  · cases ran; exact h.2
  · exact writePass ordinary _ _ _ _ _ _ _ h ran

private theorem writeVector {tid} (ordinary : tid.toProcessId ≠ .namespaceInit) (file opened id buf n)
    {c last : Context} {out} (h : SoloRawG tid c.kernel) (ran : (Pipe.vector file opened id buf n true).run c = .ok (out,last)) :
    Commitments tid last.kernel := by
  unfold Pipe.vector at ran
  obtain ⟨v,mid,got,rest⟩ := run_bind_ok ran
  have after : SoloRawG tid mid.kernel := Reads.importIovecs _ _ got ▸ h
  cases v <;> dsimp only at rest
  · cases rest; exact after.2
  · cases rest; exact after.2
  · exact writePass ordinary _ _ _ _ _ _ _ after rest

/-- At a safe solo cut the engine can write only to a pipe. Both regular
descriptions are read-only, independently of their descriptor numbers. -/
private def WritablePipes (tid : Tid) (k : KernelData) : Prop :=
  ∀ {t tab fd slot f}, k.task? tid = some t → k.fileTable? t.fileTable = some tab →
    tab.descriptors.get? fd = some slot → k.openFiles.openFiles.get? slot.openFileId = some f →
    f.Writable → ∃ p, f.target = .pipe p

private theorem WritablePipes.atPrefix {loaded tid ports past s} (safe : Llama2c.PrefixSafe loaded tid ports)
    (hist : AdmittedEdges loaded past s) (prior : ∀ e ∈ past, Ladder.exitStatus? e.events = none) :
    WritablePipes tid s.external := by
  have cut := (extend_solo_prefix hist prior []).1
  simp only [Ladder.trace,List.append_nil] at cut
  have opened := (ProvableZdr.Gate.LinuxLemmas.prefix_state safe (past.map Edge.decision)).opened
  rw [cut] at opened
  intro t tab fd slot f row atTab desc hit writable
  have seen : LinuxUserPrelude.descriptorFile? s tid fd = some f := by
    simp only [LinuxUserPrelude.descriptorFile?,Option.bind_eq_bind,row,atTab,desc,Option.bind_some,hit]
  rcases opened _ _ seen with ⟨_,hp⟩ | ⟨_,hp⟩ | ⟨_,ro⟩
  · exact ⟨_,hp⟩
  · exact ⟨_,hp⟩
  · rcases writable.2 with one | two <;> omega

private theorem WritablePipes.grows {tid k u} (h : WritablePipes tid k) (g : KernelFrame.Grows k u) :
    WritablePipes tid u := by
  apply g.induct_state (A := WritablePipes tid) @h
  intro v id start count region hit old
  unfold StackGrowth.grow
  split <;> exact old

private theorem writableTarget {ctx : Context} {tid} {table : FileTable} (cur : ctx.kernel.current = some tid)
    (files : WritablePipes tid ctx.kernel) (found : ctx.kernel.currentFileTable? = some table)
    (d : DescriptorContext ctx.kernel table) (access : WriteAccess d) : ∃ p, d.openFile.target = .pipe p := by
  simp only [KernelData.currentFileTable?,KernelData.currentTask?,cur,Option.bind_some,Option.bind_eq_some_iff] at found
  obtain ⟨_,row,atTable⟩ := found
  exact files row atTable d.descriptorPresent d.openFilePresent access.writable

private theorem writeBody {tid} (ordinary : tid.toProcessId ≠ .namespaceInit) (args : Write.Arguments) {ctx last : Context} {out}
    (h : SoloRawG tid ctx.kernel) (files : WritablePipes tid ctx.kernel) (cur : ctx.kernel.current = some tid)
    (ran : (Write.execute args).run ctx = .ok (out,last)) : Commitments tid last.kernel := by
  unfold Write.execute at ran
  have ran := Transfers.run_get_bind ran
  dsimp only at ran
  obtain ⟨table,space,d,mid,found,same,ran⟩ := Transfers.front ran
  cases d <;> dsimp only at ran
  · cases ran; exact (same ▸ h).2
  · rename_i d
    obtain ⟨checked,c,test,tail⟩ := run_bind_ok ran
    have eq : c.kernel = ctx.kernel := (Transfers.checkedWrite _ _ _ _ test).trans same
    have after : SoloRawG tid c.kernel := eq ▸ h
    cases checked <;> dsimp only at tail
    · cases tail; exact after.2
    · rename_i access
      obtain ⟨id,pipe⟩ := writableTarget cur files found d access.toWriteAccess
      try simp only [pure_bind] at tail
      unfold FileOperations.write at tail
      split at tail <;> first
        | exact writeScalar ordinary _ _ _ _ _ after tail
        | (rename_i target; rw [pipe] at target; contradiction)

private theorem writevBody {tid} (ordinary : tid.toProcessId ≠ .namespaceInit) (args : Writev.Arguments) {ctx last : Context} {out}
    (h : SoloRawG tid ctx.kernel) (files : WritablePipes tid ctx.kernel) (cur : ctx.kernel.current = some tid)
    (ran : (Writev.execute args).run ctx = .ok (out,last)) : Commitments tid last.kernel := by
  unfold Writev.execute at ran
  have ran := Transfers.run_get_bind ran
  dsimp only at ran
  obtain ⟨table,space,d,mid,found,same,ran⟩ := Transfers.front ran
  cases d <;> dsimp only at ran
  · cases ran; exact (same ▸ h).2
  · rename_i d
    obtain ⟨checked,c,test,tail⟩ := run_bind_ok ran
    have eq : c.kernel = ctx.kernel := (Transfers.checkedWriteVector _ _ test).trans same
    have after : SoloRawG tid c.kernel := eq ▸ h
    cases checked <;> dsimp only at tail
    · cases tail; exact after.2
    · rename_i access
      obtain ⟨id,pipe⟩ := writableTarget cur files found d access
      try simp only [pure_bind] at tail
      unfold FileOperations.writev at tail
      split at tail <;> first
        | exact writeVector ordinary _ _ _ _ _ after tail
        | (rename_i target; rw [pipe] at target; contradiction)

set_option maxHeartbeats 700000 in
theorem writeReplyG {loaded tid ports past s nr raw ans cpu r} (safe : Llama2c.PrefixSafe loaded tid ports)
    (hist : AdmittedEdges loaded past s) (before : ∀ e ∈ past, Ladder.exitStatus? e.events = none)
    (h : SoloRawG tid s.external) (ordinary : tid.toProcessId ≠ .namespaceInit)
    (cur : s.external.current = some tid) (number : nr = 1 ∨ nr = 20)
    (ran : Syscalls.execute s.external nr raw ans cpu = .ok r) : Commitments tid r.kernel := by
  have files : WritablePipes tid s.external := WritablePipes.atPrefix safe hist before
  rcases number with rfl | rfl
  · apply (Walk.dispatch_rel (handler := fun a => growingStacks (Write.execute (.decode a)))
      (R := Commitments tid) (post := fun _ => True) rfl _ Commitments.quiet ran).1
    intro last out body
    apply KernelFrame.stack_retries (Q := fun out u => Commitments tid u ∧ True) _ body
    intro c last v grows inner
    exact ⟨writeBody ordinary _ (h.quiet grows.quiet) (files.grows grows) (grows.quiet.current.trans cur) inner,trivial⟩
  · apply (Walk.dispatch_rel (handler := fun a => growingStacks (Writev.execute (.decode a)))
      (R := Commitments tid) (post := fun _ => True) rfl _ Commitments.quiet ran).1
    intro last out body
    apply KernelFrame.stack_retries (Q := fun out u => Commitments tid u ∧ True) _ body
    intro c last v grows inner
    exact ⟨writevBody ordinary _ (h.quiet grows.quiet) (files.grows grows) (grows.quiet.current.trans cur) inner,trivial⟩

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SoloGroupStatus.IO

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SoloGroupStatus
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUserProofs.VM LinuxUser.Syscalls KfSigkill
private theorem activeCommitments {tid k} (active : SoloReturning tid k) : ChildExitCommitments k := by
  obtain ⟨task,row,phase,_⟩ := active.active
  intro id work off hit
  obtain ⟨t,atTask,ex⟩ := Option.bind_eq_some_iff.mp hit
  obtain rfl := (active.facts.1.owner _ _ atTask).1
  cases Option.some.inj (row.symm.trans atTask)
  simp [Task.exitWork,phase] at ex

private theorem soloKillG {tid s u es out status} (h : SoloReturning tid s.external)
    (ordinary : tid.toProcessId ≠ .namespaceInit) (live : Ladder.exitStatus? out = none)
    (step : (lx_killProcessStep%) s tid.toProcessId status es false = .next u out) :
    ChildExitCommitments u.external := by
  obtain ⟨t,row,user,files⟩ := h.active
  obtain ⟨proc,group,_⟩ := h.facts.1.group t row
  have pid := (h.facts.1.owner _ _ row).2
  have belongs : (tid,t) ∈ s.external.threadsInOrder tid.toProcessId := by
    simp [KernelData.threadsInOrder,Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr row,pid]
  have edge : (match Syscalls.runOutcome s.external [] (Syscalls.Exit.fatal tid.toProcessId status) with
      | .ok r => Step.Result.next {s with external := r.kernel} (es ++ r.events)
      | .error err => .ofStop .unsupportedForm err) = .next u out := step
  by_cases work : t.robustHead ≠ 0 ∨ t.clearChildTid ≠ 0
  · have raw := fatalWithCleanup status group belongs work ordinary
    rw [raw] at edge
    cases edge
    have leaders : Procs.TaskLeaders s.external := by
      intro id task found
      obtain ⟨rfl,eq⟩ := h.facts.1.owner _ _ found
      exact eq
    exact (activeCommitments h).stage leaders group status
  · have zero : t.robustHead = 0 := Classical.byContradiction (fun bad => work (.inl bad))
    have clear : t.clearChildTid = 0 := Classical.byContradiction (fun bad => work (.inr bad))
    cases raw : Syscalls.runOutcome s.external [] (Syscalls.Exit.fatal tid.toProcessId status) with
    | error err => rw [raw] at edge; cases err <;> contradiction
    | ok r =>
      have events := inlineFatalReports status row (h.facts.1.singleton row) (.inl user)
        (pid ▸ group) (pid ▸ ordinary) zero clear files (pid ▸ raw)
      simp only [raw,events] at edge
      cases edge
      simp only [Ladder.exitStatus?,List.findSome?_append,List.findSome?_cons] at live
      cases h : es.findSome? (fun | .exit _ st => some st | _ => none) <;> simp at live

private theorem soloScanG {tid s u es out} (fuel : Nat) (old : SoloReturning tid s.external)
    (ordinary : tid.toProcessId ≠ .namespaceInit) (live : Ladder.exitStatus? out = none)
    (ran : Engine.deliverSignalsUpTo P fuel s tid es none {} = .next u out) : ChildExitCommitments u.external := by
  have finish {s : KernelState} (h : ChildExitCommitments s.external)
      (r : (lx_finishSignalDelivery%)
        {s with external := if (s.external.task? tid).any (·.sharedSignalWake) then
          s.external.modifyTask tid fun t => {t with sharedSignalWake := false} else s.external}
        es none = .next u out) : ChildExitCommitments u.external := by
    split at r <;> rw [KernelFrame.finish_external r]
    · exact IO.modifyPhase h _ _ (fun _ => rfl)
    · exact h
  induction fuel generalizing s with
  | zero => rw [Engine.deliverSignalsUpTo] at ran; exact finish (activeCommitments old) ran
  | succ fuel ih =>
    rw [Engine.deliverSignalsUpTo] at ran
    dsimp only at ran
    split at ran <;> try exact finish (activeCommitments old) ran
    rename_i task row
    split at ran <;> try exact finish (activeCommitments old) ran
    rename_i info selected
    split at ran <;> try contradiction
    rename_i proc found
    let k := Files.dequeueSignal s.external tid task info
    have after := Src.Copies.SoloReturning.dequeue old row info
    have retry (next : Engine.deliverSignalsUpTo P fuel {s with external := k} tid es none {} = .next u out) :=
      ih after next
    split at ran
    · exact retry ran
    · rename_i notIgnored
      have disposition : (proc.action info.number).handler = Signal.SIG_DFL := by
        rcases old.facts.2.2 _ _ found _ with default | ignored
        · exact default
        · simp [Signal.Action.ignores,ignored] at notIgnored
      simp only [disposition,bne_self_eq_false,Bool.false_eq_true,ite_false] at ran
      change (ite ((k.unkillable task.process && !Signal.unblockable info.number) = true) _ _) = Step.Result.next u out at ran
      split at ran
      · exact retry ran
      · cases act : Signal.defaultAction info.number <;> rw [act] at ran <;> try contradiction
        rename_i core
        have pid := (old.facts.1.owner _ _ row).2
        apply soloKillG (s := {s with external := k}) (es := es) (status := .killed info.number core) after ordinary live
        rw [← pid]
        exact ran

private theorem soloDeliverG {tid s u es out} (old : SoloReturning tid s.external)
    (ordinary : tid.toProcessId ≠ .namespaceInit) (live : Ladder.exitStatus? out = none)
    (ran : Engine.deliverSignals P s tid es = .next u out) : ChildExitCommitments u.external := by
  unfold Engine.deliverSignals at ran
  obtain ⟨v,result,frame⟩ := onUserReturn_setter ran
  apply ChildExitCommitments.setter _ frame
  obtain ⟨task,row,_⟩ := old.active
  simp only [row] at result
  split at result
  · exact soloScanG _ old ordinary live result
  · rw [KernelFrame.finish_external result]; exact activeCommitments old

theorem soloCompleteReturnG {s u tid} {r : Syscalls.Result} {value es} (ordinary : tid.toProcessId ≠ .namespaceInit)
    (raw : SoloFacts tid r.kernel)
    (files : ∀ c : KernelData.PendingSyscall r.kernel tid, VM.TerminalFilesQuiet r.kernel c.task.fileTable)
    (returned : r.outcome = .returns value) (live : Ladder.exitStatus? es = none)
    (step : Engine.completeSyscall P s tid r = .next u es) : ChildExitCommitments u.external := by
  simp only [Engine.completeSyscall,Rseq.guardTransition,returned] at step
  split at step <;> try contradiction
  split at step
  · have gaps : ∀ (c : Prop) [Decidable c] (a b),
        (if c then Step.Result.gap a else Step.Result.gap b) ≠ Step.Result.next u es := by
      intro c _ a b
      split <;> nofun
    exact (gaps _ _ _ step).elim
  cases caller : r.kernel.pendingSyscall? tid with
  | none => simp only [caller] at step; contradiction
  | some c =>
    simp only [caller] at step
    let resumed := Engine.resumeSyscall {s with external := r.kernel} c (Engine.returnFromSyscall c.entry value)
    have row := TaskAt.lookup c.toTaskAt
    apply soloDeliverG (s := resumed) (es := r.events) _ ordinary live step
    · have updated := raw.set row {c.task with phase := .user} rfl trivial
      refine ⟨updated,{c.task with phase := .user},?_,rfl,files c⟩
      change (r.kernel.setTask tid _).task? tid = _
      rw [task?_setTask,ite_eq_left rfl]

theorem soloCompleteTransferG {s u tid es} {r : Syscalls.Result} (raw : SoloTransfer tid r.kernel) (commitments : ChildExitCommitments r.kernel)

    (shape : Walk.NoRestore r.outcome) (ordinary : tid.toProcessId ≠ .namespaceInit)
    (clean : NoHiddenCompletions u) (live : Ladder.exitStatus? es = none)
    (step : Engine.completeSyscall P s tid r = .next u es) : ChildExitCommitments u.external := by
  rcases raw with held | ⟨t,e,w,sel,row,phase⟩
  · cases out : r.outcome with
    | returns v =>
      exact soloCompleteReturnG ordinary held.1
        (fun c => SoloNonSocket.terminal held.2 (TaskAt.lookup c.toTaskAt)) out live step
    | exits => rw [(completeSyscall_exits out step).1]; exact commitments
    | restores ctx fp => exact (shape.1 _ _ out).elim
    | executes entry stack => exact (shape.2 _ _ out).elim
    | blocked =>
      simp only [Engine.completeSyscall,Rseq.guardTransition,out] at step
      split at step <;> try contradiction
      split at step
      · cases step; exact commitments
      · split at step <;> try contradiction
        rename_i task hit
        have ok := held.1.2.1 tid _ hit
        contradiction
  · have pending : r.kernel.pendingSyscall? tid = none := by
      cases found : r.kernel.pendingSyscall? tid with
      | none => rfl
      | some c =>
        obtain ⟨_,atTask,call⟩ := pendingSyscall_lookup c
        cases Option.some.inj (row.symm.trans atTask)
        rw [phase] at call; contradiction
    cases out : r.outcome with
    | restores ctx fp => exact (shape.1 _ _ out).elim
    | executes entry stack => exact (shape.2 _ _ out).elim
    | exits =>
      simp [Engine.completeSyscall,Rseq.guardTransition,out,row,phase,Task.exitWork,sel] at step
      split at step <;> contradiction
    | returns v =>
      simp only [Engine.completeSyscall,Rseq.guardTransition,out,pending] at step
      -- lean-x86: a returned restart code is one of two gaps.
      have gaps : ∀ (c : Prop) [Decidable c] (a b) (x : KernelState) (y : List Event),
          (if c then Step.Result.gap a else Step.Result.gap b) ≠ Step.Result.next x y := by
        intro c _ a b x y
        split <;> nofun
      repeat' (split at step <;> try contradiction)
      all_goals exact (gaps _ _ _ _ _ step).elim
    | blocked =>
      obtain ⟨after,found,wait⟩ := Option.map_eq_some_iff.mp
        (Src.Copies.blockedObserved out row phase step)
      exact ((clean tid after found).2.1 _ _ wait).elim

theorem pending {loaded tid ports past s u es nr raw ans r} (safe : Llama2c.PrefixSafe loaded tid ports)
    (hist : AdmittedEdges loaded past s) (before : ∀ e ∈ past, Ladder.exitStatus? e.events = none)
    (h : SoloFacts tid s.external) (commitments : ChildExitCommitments s.external) (ordinary : tid.toProcessId ≠ .namespaceInit)
    (call : KernelData.PendingSyscall s.external tid) (ok : Llama2c.argsOk nr.toNat raw = true)
    (ran : Syscalls.execute s.external nr raw ans (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) (step : Engine.step P s (.reply ans) = .next u es)
    (live : Ladder.exitStatus? es = none) : ChildExitCommitments u.external := by
  have files : SoloFileRows tid s.external := SoloFileRows.atPrefix safe hist before
  have base : SoloRawG tid s.external := ⟨⟨h,files.nonSocket⟩,commitments⟩
  rcases Src.Copies.soloNumbers ok with read | write | rfl | number
  · obtain ⟨after,shape⟩ := SoloIO.readReply base.1 files call.selected read ran
    exact soloCompleteTransferG after (IO.readReplyG commitments files call.selected read ran) shape ordinary
      (safe_after_decision safe hist before step).completions live done_
  · obtain ⟨after,shape⟩ := SoloIO.writeReply safe hist before base.1 ordinary call.selected write ran
    exact soloCompleteTransferG after (IO.writeReplyG safe hist before base ordinary call.selected write ran)
      shape ordinary (safe_after_decision safe hist before step).completions live done_
  · obtain ⟨after,exits⟩ := soloExitGroupG base ordinary ran
    rw [(completeSyscall_exits exits done_).1]
    exact after.2
  · have rawFacts : SoloRaw tid r.kernel ∧ ∃ v, r.outcome = .returns v := by
      rcases number with rfl | rfl | rfl | ⟨rfl,option⟩ | basic
      · exact soloOpen base.1 ran
      · exact soloClose base.1 ran
      · exact soloIoctl base.1 files call.selected ran
      · exact soloArch base.1 call option ran
      · exact soloBasicReply base.1 basic ran
    obtain ⟨after,v,returns⟩ := rawFacts
    exact soloCompleteReturnG ordinary after.1
      (fun c => SoloNonSocket.terminal after.2 (TaskAt.lookup c.toTaskAt)) returns live done_

theorem replies : SoloGroupStatusReplies := by
  intro loaded tid ports pre s ans u es call r safe ordinary hist prior facts held ok _ ran done_ step live
  exact pending safe hist prior facts held ordinary call ok ran done_ step live
end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SoloGroupStatus

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs KfSigkill
theorem soloGroupStatusAtPrefixOf {b req weights run loaded past s st work}
    (launch : runqLaunch gateElf b req weights run loaded) (safe : Llama2c.PrefixConfined engineElf)
    (history : AdmittedEdges loaded past s) (prior : ∀ e ∈ past, Ladder.exitStatus? e.events = none)
    (found : s.external.task? run.tid = some st) (phase : st.phase = .exiting work) :
    ((s.external.process? st.process).bind (·.groupExit)).getD work.status = work.status := by
  have held := soloGroupStatusOfReplies SoloGroupStatus.replies launch safe history prior
  have owners := (soloFactsAtPrefix launch safe history prior).1
  rw [(owners.owner _ _ found).2]
  have off : run.tid ≠ pid1 := fun eq => Nat.ne_of_gt launch.2.1.child.1 (congrArg Tid.val eq)
  have committed := held off (work := work) (by rw [found]; simp [Task.exitWork,phase])
  change (groupExitOf s.external run.tid).getD work.status = _
  rw [committed]
  rfl

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
