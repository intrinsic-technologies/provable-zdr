import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SoloExitReady
import ProvableZdr.Gate.Proof.Machine.Extra.ChildTrackTrap
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUserProofs.VM

/-- A group commitment is visible only once the lone task has begun exit. -/
def SoloGroupLive (tid : Tid) (k : KernelData) : Prop :=
  ∀ t, k.task? tid = some t → t.exitWork = none →
    ∀ p, k.process? tid.toProcessId = some p → p.groupExit = none

namespace SoloGroupLive

theorem atLaunch {loaded tid launch lim body sys user ports}
    (stand : Llama2c.LaunchFor engineElf loaded tid launch lim body sys user ports) :
    SoloGroupLive tid loaded.external := by
  obtain ⟨exe,choice,_,_,built⟩ := stand.loaded
  obtain ⟨interpreter,eq⟩ := VM.load_eq_build exe _ launch choice tid built
  rw [eq]
  intro _ _ _ proc found
  let g : Process := { Process.afterExec launch.keptLimits launch.inherited.ignoredSignals with
    externalParent := launch.inherited.parentTgid.map .pid, childSubreaper := launch.inherited.childSubreaper
    unkillableCleared := launch.inherited.unkillableCleared && tid.toProcessId == ProcessId.namespaceInit }
  change ((∅ : Std.TreeMap ProcessId Process).insert tid.toProcessId g).get? tid.toProcessId = some proc at found
  simpa [← Option.some.inj ((show some g = _ by simp).trans found)] using (show g.groupExit = none from rfl)

theorem ofRows {tid k u} (old : SoloGroupLive tid k) (tasks : u.tasks = k.tasks)
    (groups : u.processes = k.processes) : SoloGroupLive tid u := by
  simpa only [SoloGroupLive,KernelData.task?,KernelData.process?,tasks,groups] using old

theorem ofExiting {tid k t work} (row : k.task? tid = some t) (phase : t.phase = .exiting work) :
    SoloGroupLive tid k := by
  intro other found live
  cases Option.some.inj (row.symm.trans found)
  simp [Task.exitWork,phase] at live

theorem run {loaded tid ports past s u es i} (safe : Llama2c.PrefixSafe loaded tid ports)
    (hist : AdmittedEdges loaded past s) (prior : ∀ e ∈ past, Ladder.exitStatus? e.events = none)
    (owners : SoloOwners tid s.external) (actions : Files.defaultActions s.external)
    (ordinary : tid.toProcessId ≠ .namespaceInit) (old : SoloGroupLive tid s.external)
    (step : Engine.step P s (.run i) = .next u es) (alive : Ladder.exitStatus? es = none) :
    SoloGroupLive tid u.external := by
  cases current : s.external.current with
  | none => simp [Engine.step,current] at step
  | some id =>
    cases entry : s.external.userExecution? id with
    | none => simp [Engine.step,current,entry] at step
    | some sr =>
      have row := TaskAt.lookup sr.toTaskAt
      obtain rfl := (owners.owner _ _ row).1
      have noExit := old _ row (by simp [Task.exitWork,Procs.user_of_isUser sr.user])
      cases ran : Attempt.run P s sr i with
      | trap fault mid =>
        obtain ⟨t,found,phase⟩ := Procs.attempt_trap_phase i sr ran
        obtain ⟨ref,lookup,task⟩ := taskAt?_of_task? found
        have trapStep : Engine.trapped P mid ref fault i.failingFrameGrowths = .next u es := by
          simpa [Engine.step,current,entry,ran,lookup] using step
        have result : Attempt.run P s sr i = .completed mid ∨ Attempt.run P s sr i = .syscall mid ∨ ∃ f, Attempt.run P s sr i = .trap f mid := .inr (.inr ⟨fault,ran⟩)
        have own := owners.attempt sr result
        have leader := (own.owner _ _ (TaskAt.lookup ref)).2
        have groups := (Files.attempt_processes generatedPlatformFrame i sr result).2.1
        obtain ⟨proc,sig,_,rfl,_⟩ := own.liveTrapStaged ref (leader ▸ ordinary)
          (fun pid p seen => actions pid p (by simpa only [KernelData.process?,groups] using seen))
          ((congrArg Task.phase task).trans phase) (terminalTrapFiles safe hist prior sr ref ran) alive trapStep
        have leaders : Procs.TaskLeaders mid.external := by
          intro id t hit
          obtain ⟨rfl,pr⟩ := own.owner _ _ hit
          exact pr
        obtain ⟨t,w,row,ex,_⟩ := Extra.ChildTrack.exiting_group_member proc (.killed sig true) leaders
          (TaskAt.lookup ref) (.inr ⟨_,(congrArg Task.phase task).trans phase⟩)
        exact ofExiting row ex
      | completed mid =>
        have groups := (Files.attempt_processes generatedPlatformFrame i sr (.inl ran)).2.1
        simp only [Engine.step,current,Option.isNone_some,Bool.false_and,Bool.false_eq_true,ite_false,entry,ran] at step
        cases step
        exact fun _ _ _ p hit => noExit p (by simpa only [KernelData.process?,groups] using hit)
      | syscall mid =>
        have groups := (Files.attempt_processes generatedPlatformFrame i sr (.inr (.inl ran))).2.1
        simp only [Engine.step,current,Option.isNone_some,Bool.false_and,Bool.false_eq_true,ite_false,entry,ran] at step
        cases registered : mid.external.userExecution? id with
        | none => simp [registered] at step
        | some caller =>
          simp [registered,Engine.enterSyscall] at step
          obtain ⟨rfl,_⟩ := step
          exact fun _ _ _ p hit => noExit p (by simpa only [KernelData.process?,KernelData.setTask,groups] using hit)
      | reject | gap => simp [Engine.step,current,entry,ran] at step

theorem stageReply {loaded tid ports past s u es ans t work r}
    (safe : Llama2c.PrefixSafe loaded tid ports) (history : AdmittedEdges loaded past s)
    (live : ∀ e ∈ past, Ladder.exitStatus? e.events = none)
    (old : SoloOwners tid s.external) (modes : SoloModes s.external) 
    (clean : NoHiddenCompletions s) (cur : s.external.current = some tid)
    (row : s.external.task? tid = some t) (phase : t.phase = .exiting work)
    (early : work.stage = .cleanup ∨ work.stage = .release)
    (ran : Syscalls.runOutcome s.external ans (Syscalls.advanceExit work) (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) :
    SoloGroupLive tid u.external := by
  have noWait : work.wait = none := by simpa only [phase,SoloMode] using modes tid t row
  have changed : r.outcome = .exits ∧ SoloStageUpdate s.external r.kernel tid work := by
    rcases early with cleanup | release
    · exact soloCleanup cur row (fun id t e w f b => ((clean id t f).2.1 e w b).elim) cleanup ran
    · obtain ⟨out,next⟩ := soloRelease cur row (old.singleton row) phase release noWait
        (soloTerminalFiles safe history live row) ran
      exact ⟨out,s.external,{work with stage := .notify},rfl,rfl,rfl,next⟩

  obtain ⟨v,w,tasks,_,_,next⟩ := changed.2
  rw [(completeSyscall_exits changed.1 done_).1,next]
  have found : v.task? tid = some t := by simpa only [KernelData.task?,tasks] using row
  apply ofExiting (t := {t with phase := .exiting w}) (work := w) _ rfl
  change (v.modifyTask tid _).task? tid = _
  simp [task?_modifyTask,found]

theorem reap {tid k} (old : SoloGroupLive tid k) (pid : ProcessId) :
    SoloGroupLive tid (k.reapProcess pid) := by
  intro t row live proc group
  change (k.reapProcess pid).tasks[tid]? = some t at row
  simp only [KernelData.reapProcess,Std.TreeMap.getElem?_map] at row
  obtain ⟨before,found,rfl⟩ := Option.map_eq_some_iff.mp row
  simp only [KernelData.reapProcess,KernelData.process?,Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_erase] at group
  split at group <;> try contradiction
  apply old _ found _ proc group
  split at live
  · rename_i ph
    split at live
    · simp_all [Task.exitWork]
    · exact live
  · exact live

end SoloGroupLive
def SoloGroupReplies : Prop :=
  ∀ {loaded tid ports pre s ans u es} (call : KernelData.PendingSyscall s.external tid) (r : Syscalls.Result),
    Llama2c.PrefixSafe loaded tid ports → tid.toProcessId ≠ .namespaceInit →
    AdmittedEdges loaded pre s → (∀ e ∈ pre, Ladder.exitStatus? e.events = none) →
    SoloFacts tid s.external → SoloGroupLive tid s.external →
    Llama2c.argsOk (Engine.syscallNumber call.entry.context).toNat
      (Engine.syscallArguments call.entry.context) = true →
    s.external.pendingSyscall? tid = some call →
    Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) ans (Engine.cpuInfo P) = .ok r →
    Engine.completeSyscall P s tid r = .next u es → Engine.step P s (.reply ans) = .next u es →
    Ladder.exitStatus? es = none → SoloGroupLive tid u.external

theorem soloGroupLiveOfReplies {b req weights run loaded past s} (replies : SoloGroupReplies)
    (launch : runqLaunch gateElf b req weights run loaded) (safe : Llama2c.PrefixConfined engineElf)
    (history : AdmittedEdges loaded past s) (prior : ∀ e ∈ past, Ladder.exitStatus? e.events = none) :
    SoloGroupLive run.tid s.external := by
  have stand := launch.2.1
  have psafe : Llama2c.PrefixSafe loaded run.tid soloPorts := safe _ _ _ _ _ _ _ _ stand
  have ordinary : run.tid.toProcessId ≠ .namespaceInit :=
    fun eq => (Nat.ne_of_gt stand.child.1) (congrArg ProcessId.val eq)
  have walk {j} (rest : List Edge) (tail : AdmittedEdges j rest s)
      (noExit : ∀ e ∈ rest, Ladder.exitStatus? e.events = none) {pre}
      (history : AdmittedEdges loaded pre j) (prior : ∀ e ∈ pre, Ladder.exitStatus? e.events = none)
      (held : SoloGroupLive run.tid j.external) : SoloGroupLive run.tid s.external := by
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
        ((privconst% ProvableZdr.Gate.TraceProofs.DecisionReplay ProvableZdr.Gate.FrameProofs.append_edges)
          history (show AdmittedEdges e.before [e] e.after from ⟨rfl,step,rfl⟩))
      · intro x member
        rcases List.mem_append.mp member with before | last
        · exact prior x before
        · exact List.mem_singleton.mp last ▸ allowed
      · cases decision : e.decision with
        | network id ev =>
          rw [decision] at step
          have view := EngineProjection.network_view step
          exact held.ofRows (congrArg (fun v : EngineProjection.EngineSocketView => v.machine.external.tasks) view)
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
          obtain ⟨_,_,_,_,rfl⟩ := reaped
          exact held.reap pid
        | run i =>
          exact held.run psafe history prior old actions ordinary (decision ▸ step) allowed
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
          · exact SoloGroupLive.stageReply psafe history prior old modes clean sel row ex early ran done_
  exact walk past history prior (pre := []) rfl (by simp) (.atLaunch stand)


open LinuxUser.Syscalls

namespace SoloGroupLive

theorem setLiveIf {tid k id task} (old : SoloGroupLive tid k) (row : k.task? id = some task)
    (v : Task) (phase : v.exitWork = none → task.exitWork = none) : SoloGroupLive tid (k.setTask id v) := by
  intro t found live
  rw [task?_setTask] at found
  split at found
  · subst id
    cases found
    exact old _ row (phase live)
  · exact old _ found live

theorem setLive {tid k id task} (old : SoloGroupLive tid k) (row : k.task? id = some task)
    (v : Task) (live : task.exitWork = none) : SoloGroupLive tid (k.setTask id v) :=
  old.setLiveIf row v (fun _ => live)

theorem modifySame {tid k} (old : SoloGroupLive tid k) (id : Tid) (f : Task → Task)
    (phase : ∀ t, (f t).phase = t.phase) : SoloGroupLive tid (k.modifyTask id f) := by
  intro t found live
  rw [task?_modifyTask] at found
  split at found
  · subst id
    obtain ⟨v,row,rfl⟩ := Option.map_eq_some_iff.mp found
    exact old _ row (by simpa only [Task.exitWork,phase] using live)
  · exact old _ found live

theorem modifyGroup {tid k} (old : SoloGroupLive tid k) (pid : ProcessId) (f : Process → Process)
    (same : ∀ p, (f p).groupExit = p.groupExit) : SoloGroupLive tid (k.modifyProcess pid f) := by
  intro t row live p found
  rw [Procs.process?_modifyProcess] at found
  split at found
  · obtain ⟨q,hit,rfl⟩ := Option.map_eq_some_iff.mp found
    subst pid
    exact (same q).trans (old t row live q hit)
  · exact old t row live p found

theorem memory {tid k u} (old : SoloGroupLive tid k) (frame : Procs.MemoryFrame k u) : SoloGroupLive tid u := by
  cases frame
  exact old

end SoloGroupLive

theorem soloRefreshG {tid s u es out} (old : SoloGroupLive tid s.external)
    (step : Rseq.onUserReturn tid (.next s es) = .next u out) : SoloGroupLive tid u.external ∧ out = es := by
  simp only [Rseq.onUserReturn] at step
  cases ran : Rseq.refreshIfNotified s.external tid with
  | error err => rw [ran] at step; cases err <;> contradiction
  | ok k =>
    rw [ran] at step
    cases step
    refine ⟨?_,rfl⟩
    unfold Rseq.refreshIfNotified at ran
    split at ran
    · let R := fun k u => SoloGroupLive tid k → SoloGroupLive tid u
      exact Files.refresh_relation R (fun _ => id) (fun a b => b ∘ a)
        (fun copied base => base.memory (Procs.MemoryFrame.copy copied))
        (fun k t base => base.modifySame t Rseq.clear (fun _ => rfl))
        (fun k t base => base.modifySame t _ (fun _ => rfl)) ran old
    · cases ran; exact old

private theorem dequeueG {tid k t} (h : SoloGroupLive tid k) (row : k.task? tid = some t) (info : Signal.Info) :
    SoloGroupLive tid (Files.dequeueSignal k tid t info) := by
  unfold Files.dequeueSignal
  split
  · refine SoloGroupLive.modifySame ?_ _ _ (fun _ => rfl)
    exact h.setLiveIf row _ (fun live => live)
  · refine SoloGroupLive.modifySame ?_ _ _ (fun _ => rfl)
    exact h.modifyGroup _ _ (fun _ => rfl)

private theorem soloKillG {tid s u es out status} (h : SoloReturning tid s.external) (groupLive : SoloGroupLive tid s.external)
    (ordinary : tid.toProcessId ≠ .namespaceInit) (live : Ladder.exitStatus? out = none)
    (step : (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep) s tid.toProcessId status es false = .next u out) :
    SoloGroupLive tid u.external := by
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
    obtain ⟨after,w,atTask,phase,_⟩ := Extra.ChildTrack.exiting_group_member proc status leaders row (.inl user)
    exact SoloGroupLive.ofExiting (pid ▸ atTask) phase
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

private theorem soloScanG {tid s u es out} (fuel : Nat) (old : SoloReturning tid s.external) (groupLive : SoloGroupLive tid s.external)
    (ordinary : tid.toProcessId ≠ .namespaceInit) (live : Ladder.exitStatus? out = none)
    (ran : Engine.deliverSignalsUpTo P fuel s tid es none {} = .next u out) : SoloGroupLive tid u.external := by
  have finish {s : KernelState} (h : SoloGroupLive tid s.external)
      (r : (privconst% LinuxUser.Engine LinuxUser.Engine.finishSignalDelivery)
        {s with external := if (s.external.task? tid).any (·.sharedSignalWake) then
          s.external.modifyTask tid fun t => {t with sharedSignalWake := false} else s.external}
        es none = .next u out) : SoloGroupLive tid u.external := by
    split at r <;> rw [KernelFrame.finish_external r]
    · exact h.modifySame _ _ (fun _ => rfl)
    · exact h
  induction fuel generalizing s with
  | zero => rw [Engine.deliverSignalsUpTo] at ran; exact finish groupLive ran
  | succ fuel ih =>
    rw [Engine.deliverSignalsUpTo] at ran
    dsimp only at ran
    split at ran <;> try exact finish groupLive ran
    rename_i task row
    split at ran <;> try exact finish groupLive ran
    rename_i info selected
    split at ran <;> try contradiction
    rename_i proc found
    let k := Files.dequeueSignal s.external tid task info
    have after := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SoloReturn
      ProvableZdr.Gate.Proof.Extra.EngineReplay.SoloReturning.dequeue) old row info
    have liveAfter : SoloGroupLive tid k := dequeueG groupLive row info
    have retry (next : Engine.deliverSignalsUpTo P fuel {s with external := k} tid es none {} = .next u out) :=
      ih after liveAfter next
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
        apply soloKillG (s := {s with external := k}) (es := es) (status := .killed info.number core) after liveAfter ordinary live
        rw [← pid]
        exact ran

private theorem soloDeliverG {tid s u es out} (old : SoloReturning tid s.external) (groupLive : SoloGroupLive tid s.external)
    (ordinary : tid.toProcessId ≠ .namespaceInit) (live : Ladder.exitStatus? out = none)
    (ran : Engine.deliverSignals P s tid es = .next u out) : SoloGroupLive tid u.external := by
  have keep (res : Step.Result) (run : Rseq.onUserReturn tid res = .next u out)
      (pre : ∀ v ev, res = .next v ev → Ladder.exitStatus? ev = none → SoloGroupLive tid v.external) :
      SoloGroupLive tid u.external := by
    cases res with
    | next v events =>
      have same : out = events := by
        cases refresh : Rseq.refreshIfNotified v.external tid with
        | error err => cases err <;> simp [Rseq.onUserReturn,refresh,Step.Result.ofStop] at run
        | ok k => simp only [Rseq.onUserReturn,refresh,Step.Result.next.injEq] at run; exact run.2.symm
      exact (soloRefreshG (pre v events rfl (same ▸ live)) run).1
    | _ => cases run
  unfold Engine.deliverSignals at ran
  apply keep _ ran
  intro v events result allowed
  obtain ⟨task,row,_⟩ := old.active
  simp only [row] at result
  split at result
  · exact soloScanG _ old groupLive ordinary allowed result
  · rw [KernelFrame.finish_external result]; exact groupLive

theorem soloCompleteReturnG {s u tid} {r : Syscalls.Result} {value es} (ordinary : tid.toProcessId ≠ .namespaceInit)
    (raw : SoloFacts tid r.kernel) (groupLive : SoloGroupLive tid r.kernel)
    (files : ∀ c : KernelData.PendingSyscall r.kernel tid, VM.TerminalFilesQuiet r.kernel c.task.fileTable)
    (returned : r.outcome = .returns value) (live : Ladder.exitStatus? es = none)
    (step : Engine.completeSyscall P s tid r = .next u es) : SoloGroupLive tid u.external := by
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
    apply soloDeliverG (s := resumed) (es := r.events) _ _ ordinary live step
    · have updated := raw.set row {c.task with phase := .user} rfl trivial
      refine ⟨updated,{c.task with phase := .user},?_,rfl,files c⟩
      change (r.kernel.setTask tid _).task? tid = _
      rw [task?_setTask,ite_eq_left rfl]
    · exact groupLive.setLive row _ (by change c.task.exitWork = none; rw [Task.exitWork,(pendingSyscall_lookup c).2.2])

theorem soloCompleteTransferG {s u tid es} {r : Syscalls.Result} (raw : SoloTransfer tid r.kernel)
    (groupLive : SoloGroupLive tid r.kernel)
    (shape : Walk.NoRestore r.outcome) (ordinary : tid.toProcessId ≠ .namespaceInit)
    (clean : NoHiddenCompletions u) (live : Ladder.exitStatus? es = none)
    (step : Engine.completeSyscall P s tid r = .next u es) : SoloGroupLive tid u.external := by
  rcases raw with held | ⟨t,e,w,sel,row,phase⟩
  · cases out : r.outcome with
    | returns v =>
      exact soloCompleteReturnG ordinary held.1 groupLive
        (fun c => SoloNonSocket.terminal held.2 (TaskAt.lookup c.toTaskAt)) out live step
    | exits => rw [(completeSyscall_exits out step).1]; exact groupLive
    | restores ctx fp => exact (shape.1 _ _ out).elim
    | executes entry stack => exact (shape.2 _ _ out).elim
    | blocked =>
      simp only [Engine.completeSyscall,Rseq.guardTransition,out] at step
      split at step <;> try contradiction
      split at step
      · cases step; exact groupLive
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
        ((privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SoloTransfer
          ProvableZdr.Gate.Proof.Extra.EngineReplay.blockedObserved) out row phase step)
      exact ((clean tid after found).2.1 _ _ wait).elim


end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
