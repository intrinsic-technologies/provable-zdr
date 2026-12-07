import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SiteConstruction
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SoloSite
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ReadWriterHistory
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SoloBlockedParks
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.EntryProgress
import ProvableZdr.Gate.Proof.Machine.Fields.Seccomp
import ProvableZdr.Gate.Proof.Machine.Fields.Pid1
import ProvableZdr.Gate.Proof.Machine.Fields.ChildCallSteps
import ProvableZdr.Gate.Proof.Sub.KfChild.SigQuiet

/-! # H0: the paired syscall site at a recorded source and after a matched run

`recordedSiteSrc` is the statement of `Premises.recordedSite` (`RecordedSiteSrc`), spelled out so
that the premise module can import this one. `engineRunReplySiteAt` proves `EngineRunReplySite`,
whose statement `EngineRunReplySiteAt` copies. The joint engine's signal flag after the run comes
from `EngineQuiet`, which holds only for a task with the engine image. `engineRunReplySiteSrc`
adds the recorded-site facts for the after-run origin. -/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserPrelude LinuxUserProofs
open LinuxUserProofs.EngineProjection

/-! ## The standalone call -/

/-- The standalone half of every pending site on a live admitted prefix. The quiet call is
`soloCallQuietOf` (`Src.SoloSite`). -/
theorem soloPendingAt {b req weights run loaded past s e} (replies : SoloSiteReplies)
    (launch : runqLaunch gateElf b req weights run loaded) (safe : Llama2c.PrefixConfined engineElf)
    (hist : AdmittedEdges loaded past s) (live : ∀ x ∈ past, Ladder.exitStatus? x.events = none) :
    SoloPendingAt run s e := by
  intro st current found phase
  obtain ⟨ref, _, task, _⟩ := pendingSyscall?_of current found phase
  have clean := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.EntryProgress
    ProvableZdr.Gate.Proof.Extra.EngineReplay.noFiltersAtEntry) (safe _ _ _ _ _ _ _ _ launch.2.1) hist live ref
  obtain ⟨quiet, refresh, kvm⟩ := soloCallQuietOf replies launch safe hist live found phase
  exact ⟨current, found, phase, task ▸ clean, quiet, refresh, kvm⟩

/-! ## The recorded source -/

/-- While the recorded joint engine has no exit work, descriptors 0 to 4 resolve to corresponding
targets on both kernels, or are absent on both (`NextSource.files`). -/
theorem recordedTargets {h j w i q run joint b req weights loaded past s t}
    (inv : Invariant installed h j w) (src : SourceFacts h j) (rec : Recorded h i q run joint)
    (cur : Current h i q run.tid) (launch : runqLaunch gateElf b req weights run loaded)
    (pre : ProjectionPrefix run joint loaded run.steps past s) (source : NextSource run past j s)
    (found : j.external.task? run.tid = some t) (live : t.exitWork = none) : ReplyFdTargets run j s :=
  (source.files t found live).targets

/-- At a recorded pending call, both input pipes hold the same bytes: their chunk layouts agree
(`NextSource.files`). The flattening is `bytesOfInputLayout` (`Src.PairAtSource`, which imports
this module's premise). -/
theorem recordedInputBytes {h j w i q run joint b req weights loaded past s t e}
    (inv : Invariant installed h j w) (src : SourceFacts h j) (rec : Recorded h i q run joint)
    (cur : Current h i q run.tid) (launch : runqLaunch gateElf b req weights run loaded)
    (pre : ProjectionPrefix run joint loaded run.steps past s) (source : NextSource run past j s)
    (current : j.external.current = some run.tid) (found : j.external.task? run.tid = some t)
    (phase : t.phase = .syscall e) :
    Llama2c.pipeBytes j run.source = Llama2c.pipeBytes s soloPorts.source := by
  obtain ⟨p,q,jp,sq,same,_⟩ := (source.files t found (by simp [Task.exitWork,phase])).stdin
  simpa only [Llama2c.pipeBytes,jp,sq,Option.map_some,Option.getD_some,List.flatMap_def] using
    congrArg List.flatten same

/-- The joint half of the input writer: the joint input pipe has no writer. This is
`sourceStdinClosed` (`Src.ReadWriterHistory`). -/
theorem recordedJointInputClosed {h j w i q run joint b req weights loaded t}
    (inv : Invariant installed h j w) (src : SourceFacts h j) (rec : Recorded h i q run joint)
    (cur : Current h i q run.tid) (launch : runqLaunch gateElf b req weights run loaded)
    (found : j.external.task? run.tid = some t) : j.external.pipeHasWriter run.source = false :=
  sourceStdinClosed inv src rec cur launch found

/-- While the recorded joint engine has no exit work, neither input pipe has a writer. The
standalone half is `soloInputClosed` (`Src.SoloSite`). -/
theorem recordedInputWriter {h j w i q run joint b req weights loaded past s t} (replies : SoloSiteReplies)
    (safe : Llama2c.PrefixConfined engineElf)
    (inv : Invariant installed h j w) (src : SourceFacts h j) (rec : Recorded h i q run joint)
    (cur : Current h i q run.tid) (launch : runqLaunch gateElf b req weights run loaded)
    (pre : ProjectionPrefix run joint loaded run.steps past s) (source : NextSource run past j s)
    (found : j.external.task? run.tid = some t) (live : t.exitWork = none) :
    j.external.pipeHasWriter run.source = s.external.pipeHasWriter soloPorts.source := by
  rw [recordedJointInputClosed inv src rec cur launch found,
    soloInputClosed replies launch safe pre.history.admitted (source.live t found live)]

/-- H0 at a recorded source: the statement of `RecordedSiteSrc`. -/
theorem recordedSiteSrc (replies : SoloSiteReplies)
    (safe : Llama2c.PrefixConfined engineElf) :
    ∀ {run loaded j s t e}, RecordedReplySource run loaded j s → j.external.current = some run.tid →
      j.external.task? run.tid = some t → t.phase = .syscall e →
      ∃ st, ChildSyscallSiteSrc run loaded j s t st e := by
  intro run loaded j s t e record current found phase
  obtain ⟨h,w,i,q,joint,b,req,weights,past,inv,src,rec,cur,launch,pre,source⟩ := record
  have live : t.exitWork = none := by simp [Task.exitWork,phase]
  exact siteOfSource_of_frames inv src rec cur launch pre source current found phase
    (soloPendingAt replies launch safe pre.history.admitted (source.live t found live))
    ⟨recordedTargets inv src rec cur launch pre source found live,
      recordedInputBytes inv src rec cur launch pre source current found phase,
      recordedInputWriter replies safe inv src rec cur launch pre source found live⟩

/-! ## The call issued by a matched run -/

/-- Copy (`Src.ExitGroupPacket.issuedLive`). -/
private theorem issuedSilent {j finish tid i mid events} (jr : KernelData.UserExecution j.external tid)
    (registered : j.external.userExecution? tid = some jr) (ran : Attempt.run P j jr i = .syscall mid)
    (step : Engine.step P j (.run i) = .next finish events) : events = [] := by
  simp only [Engine.step,jr.selected,Option.isNone_some,Bool.false_and,Bool.false_eq_true,ite_false,registered,ran] at step
  split at step <;> try contradiction
  exact (Step.Result.next.inj step).2.symm

/-- Copy (`Src.ExitGroupPacket.afterIssue`). -/
private theorem issuedPrefix {loaded past s next i events} (hist : AdmittedEdges loaded past s)
    (live : ∀ e ∈ past, Ladder.exitStatus? e.events = none)
    (step : Engine.step P s (.run i) = .next next events) (silent : events = []) :
    let extended := past ++ [Edge.mk s (.run i) next events]
    AdmittedEdges loaded extended next ∧ ∀ e ∈ extended, Ladder.exitStatus? e.events = none := by
  intro extended
  refine ⟨(privconst% ProvableZdr.Gate.TraceProofs.DecisionReplay ProvableZdr.Gate.FrameProofs.append_edges)
    hist (show AdmittedEdges s [⟨s,.run i,next,events⟩] next from ⟨rfl,step,rfl⟩),?_⟩
  intro e member
  rcases List.mem_append.mp member with before | last
  · exact live e before
  · cases List.mem_singleton.mp last; rw [silent]; rfl

/-- Copy of `ChildCalls.refresh`, from its rseq field alone: no rseq refresh is pending. -/
private theorem noRseqRefresh {s : KernelState} (rseq : NoRseq s)
    (valid : s.external.tasksValid = true) {tid : Tid} {task : Task}
    (found : s.external.task? tid = some task) : task.rseqNotify = false := by
  have unregistered := rseq tid task found
  simp only [KernelData.tasksValid, Bool.and_eq_true] at valid
  have here := List.all_eq_true.mp valid.2 (tid, task)
    (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found)
  simp only [Bool.and_eq_true] at here
  have notify := here.1.2
  cases flag : task.rseqNotify
  · rfl
  · simp [flag, unregistered] at notify

/-- The joint engine's call just issued by a run is a startup-call pending site. The signal
flag reads only the task's signal view, which the attempt keeps, and the source engine is quiet
because its group is not killed. -/
theorem runJointPending {h j w i finish events tid mid t e} {jr : KernelData.UserExecution j.external tid}
    (inv : Invariant installed h j w) (src : SourceFacts h j) (child : tid ≠ pid1)
    (engine : childExecutable j tid = some 4)
    (reg : j.external.userExecution? tid = some jr) (ran : Attempt.run P j jr i = .syscall mid)
    (step : Engine.step P j (.run i) = .next finish events)
    (current : finish.external.current = some tid)
    (found : finish.external.task? tid = some t) (phase : t.phase = .syscall e) :
    StartupCall.Pending finish tid t e := by
  have mi := src.machine
  have filters := Fields.Seccomp.step_run inv mi step tid t found
  have kvm := (Fields.Pid1.step_run inv mi step).noKvm
  have rseq := ChildCases.childRseq_step_run inv mi step
  have row : j.external.task? tid = some jr.task := TaskAt.lookup jr.toTaskAt
  have user : jr.task.phase = .user := Procs.user_of_isUser jr.user
  have liveJ : jr.task.exitWork = none := by rw [Task.exitWork,user]
  have awake : ∀ ctx, jr.task.phase ≠ .parked ctx := by intro ctx parked; rw [user] at parked; cases parked
  obtain ⟨_,prior⟩ := mi.procs
  have quietJ : jr.task.signalPending = false := by
    have alive := src.extra.replay.unkilled child row liveJ engine awake
    cases atP : j.external.process? tid.toProcessId with
    | none => simp [Unkilled,atP] at alive
    | some p =>
      have clean : p.groupExit = none := by simp [Unkilled,atP] at alive; exact alive.1.1
      exact Sub.KfChild.source_engine_quiet mi child engine row ((prior.leaders _ _ row) ▸ atP) liveJ clean
  have view := attempt_signalFrame generatedPlatformFrame.signalFrame tid i jr (.inr (.inl ran))
  have mf := (Procs.Facts.attempt generatedPlatformFrame i jr (.inr (.inl ran)) prior).1
  simp only [Engine.step,jr.selected,Option.isNone_some,Bool.false_and,Bool.false_eq_true,ite_false,reg,ran] at step
  cases callerAt : mid.external.userExecution? tid with
  | none => rw [callerAt] at step; contradiction
  | some caller =>
    rw [callerAt] at step; cases step
    have hit := TaskAt.lookup caller.toTaskAt
    rw [row,hit] at view
    simp only [Option.map_some,Option.some.injEq,taskSignalView,Prod.mk.injEq] at view
    obtain ⟨_,_,pending,wake,mask⟩ := view
    let saved := SyscallEntry.mk (Machine.ThreadContext.capture mid)
    let newTask := {caller.task with phase := Task.Phase.syscall saved}
    have facts := Procs.syscall_issue_facts mf caller.selected hit (Procs.user_of_isUser caller.user) saved
      (fun eq => (child eq).elim)
    have newRow : (mid.external.setTask tid newTask).task? tid = some newTask := by simp [task?_setTask]
    change (mid.external.setTask tid newTask).task? tid = some t at found
    have same : t = newTask := Option.some.inj (found.symm.trans newRow)
    subst same
    have flag : caller.task.signalPending = jr.task.signalPending := by
      unfold Task.signalPending Task.unblockedSignals
      rw [wake,pending,mask]
      exact rfl
    have quiet : caller.task.signalPending = false := flag.trans quietJ
    exact ⟨current,found,phase,filters,quiet,noRseqRefresh rseq facts.tasks found,kvm⟩

/-- The statement of `EngineRunReplySite` (`Src.ExitGroupPacket`), spelled out so that this module
need not import that one. -/
def EngineRunReplySiteAt : Prop :=
  ∀ {h j w idx q i finish events run joint b req weights loaded past s mid next}
    {jr : KernelData.UserExecution j.external run.tid},
    Invariant installed h j w → SourceFacts h j → Recorded h idx q run joint →
    Current h idx q run.tid → childExecutable j run.tid = some 4 →
    runqLaunch gateElf b req weights run loaded →
    ProjectionPrefix run joint loaded run.steps past s → NextSource run past j s →
    j.external.userExecution? run.tid = some jr → Attempt.run P j jr i = .syscall mid →
    Engine.step P j (.run i) = .next finish events →
    Engine.step P s (.run i) = .next next events →
    RunSuccess run.tid run.sink soloPorts.sink (LiveOpen run.tid 7) finish next →
    ∀ (ref : KernelData.PendingSyscall finish.external run.tid), ChildEngineEntry ref.entry →
      ∃ st, ChildSyscallSite run finish next ref.task st ref.entry

/-- H0 after a matched run that issues a call. -/
theorem engineRunReplySiteAt (replies : SoloSiteReplies)
    (safe : Llama2c.PrefixConfined engineElf) : EngineRunReplySiteAt := by
  intro h j w idx q i finish events run joint b req weights loaded past s mid next jr inv src _ _ engine launch
    pre source reg ran js ss post ref policy
  have row := TaskAt.lookup jr.toTaskAt
  have user := Procs.user_of_isUser jr.user
  obtain ⟨hist,live⟩ := issuedPrefix pre.history.admitted
    (source.live _ row (by rw [Task.exitWork,user])) ss (issuedSilent jr reg ran js)
  have off : run.tid ≠ pid1 := fun eq => (Nat.ne_of_gt launch.2.1.child.1) (congrArg Tid.val eq)
  obtain ⟨current, found, phase⟩ := pendingSyscall_lookup ref
  have atJoint : (finish.external.task? run.tid).map Task.phase = some (.syscall ref.entry) := by
    simp [found,phase]
  cases post with
  | user entry => have incompatible := entry.active; rw [atJoint] at incompatible; cases incompatible
  | syscall saved jointAt soloAt related =>
    cases Option.some.inj (jointAt.symm.trans atJoint)
    exact bareSite (runJointPending inv src off engine reg ran js current found phase)
      (soloPendingAt replies launch safe hist live) soloAt {related with ext := liveOpen_live related.ext}
      related.ext.extra.2 policy

/-! ## The paired resources through a matched run -/

/-- The child's file table, as `descriptorFile?` reads it. -/
private def childTable (k : KernelData) (tid : Tid) : Option FileTable :=
  (k.task? tid).bind fun t => k.fileTable? t.fileTable

/-- Copy (the private `rows`, `Src.ReadOpenCarry`), with the open descriptions. -/
private def RunRows (tid : Tid) (k u : KernelData) : Prop :=
  childTable u tid = childTable k tid ∧ u.pipes = k.pipes ∧ u.openFiles = k.openFiles

/-- Copy (the private `setPhase`, `Src.ReadOpenCarry`). -/
private theorem rowsSetPhase (k : KernelData) (t id : Tid) (task : Task) (phase : Task.Phase)
    (found : k.task? id = some task) : RunRows t k (k.setTask id {task with phase}) := by
  refine ⟨?_,rfl,rfl⟩
  by_cases same : id = t
  · subst t; simp only [childTable,task?_setTask,ite_true,found,Option.bind_some]; rfl
  · simp only [childTable,task?_setTask,ite_eq_right same]; rfl

/-- Copy (the private `modifiedRows`, `Src.ReadOpenCarry`). -/
private theorem rowsModified (k : KernelData) (t id : Tid) (f : Task → Task)
    (same : ∀ x, (f x).fileTable = x.fileTable) : RunRows t k (k.modifyTask id f) := by
  refine ⟨?_,rfl,rfl⟩
  simp only [childTable,task?_modifyTask]
  by_cases atId : id = t
  · subst t
    simp only [ite_true]
    cases slot : k.task? id with
    | none => rfl
    | some x =>
      change k.fileTable? (f x).fileTable = k.fileTable? x.fileTable
      rw [same]
  · rw [ite_eq_right atId]
    rfl

/-- Copy (the private `nontrappingRows`, `Src.ReadOpenCarry`), with the open descriptions. -/
private theorem nontrappingRows {s u : KernelState} {tid i es} (t : Tid)
    {user : KernelData.UserExecution s.external tid} (found : s.external.userExecution? tid = some user)
    (pass : ∃ mid, Attempt.run P s user i = .completed mid ∨ Attempt.run P s user i = .syscall mid)
    (step : Engine.step P s (.run i) = .next u es) : RunRows t s.external u.external := by
  have trans {k u v} (a : RunRows t k u) (b : RunRows t u v) : RunRows t k v :=
    ⟨b.1.trans a.1,b.2.1.trans a.2.1,b.2.2.trans a.2.2⟩
  have attempt := @Files.attempt_relation (RunRows t) trans (by
    intro s u stamp fault raw
    obtain ⟨b,change⟩ := (generatedPlatformFrame s u stamp fault raw).changes
    rcases change with eq | ⟨id,task,trap,_,found,_,eq⟩
    · rw [eq]; exact ⟨rfl,rfl,rfl⟩
    · rw [eq]; exact rowsSetPhase {s.external with backing := b} t id task (.trapped trap) found) (by
      intro k u tid trap repair
      unfold Attempt.repairWrite? at repair
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at repair
      obtain ⟨_,_,_,_,_,_,_,_,_,copy,rfl⟩ := repair
      unfold KernelData.copyFilePage at copy
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at copy
      obtain ⟨_,_,⟨_,_⟩,_,rfl⟩ := copy
      exact trans (show RunRows t k _ from ⟨rfl,rfl,rfl⟩) (rowsModified _ _ _ _ (fun _ => rfl))) (by
      intro k u id trap fail growth
      obtain ⟨_,_,_,_,_,_,_,_,_,rfl⟩ := growStack?_eq_some growth
      unfold StackGrowth.grow
      split <;> exact trans (show RunRows t k _ from ⟨rfl,rfl,rfl⟩) (rowsModified _ _ _ _ (fun _ => rfl)))
  rcases Files.run_relation_or_trapped (RunRows t) (fun i user ran => attempt i user ran)
    (fun caller entry h => trans h (rowsSetPhase _ _ _ _ _ (TaskAt.lookup caller.toTaskAt))) step with
      held | ⟨actor,task,_,_,_,cur,row,ran,_⟩
  · exact held
  · obtain rfl := Option.some.inj (user.selected.symm.trans cur)
    cases Option.some.inj (found.symm.trans row)
    obtain ⟨_,ok | ok⟩ := pass <;> rw [ok] at ran <;> contradiction

private theorem descriptorFile_table (k : KernelState) (tid : Tid) (fd : Nat) :
    descriptorFile? k tid fd = (childTable k.external tid).bind fun table =>
      (table.descriptors.get? fd).bind fun entry => k.external.openFiles.openFiles.get? entry.openFileId := by
  simp only [descriptorFile?,childTable]
  cases k.external.task? tid <;> rfl

private theorem descriptorFile_rows {tid : Tid} {k u : KernelState} (rows : RunRows tid k.external u.external)
    (fd : Nat) : descriptorFile? u tid fd = descriptorFile? k tid fd := by
  rw [descriptorFile_table,descriptorFile_table,rows.1,rows.2.2]

private theorem SiteResources.carry {run j s u v} (old : SiteResources run j s)
    (joint : RunRows run.tid j.external u.external) (solo : RunRows run.tid s.external v.external) :
    SiteResources run u v := by
  obtain ⟨targets,bytes,writer⟩ := old
  refine ⟨fun fd member => ?_,?_,?_⟩
  · rw [descriptorFile_rows joint,descriptorFile_rows solo]; exact targets fd member
  · simpa only [Llama2c.pipeBytes,KernelData.pipe?,joint.2.1,solo.2.1] using bytes
  · simpa only [KernelData.pipeHasWriter,joint.2.2,solo.2.2] using writer

/-- `EngineRunReplySite` with the recorded-site facts, for the after-run origin. As in
`carryAfterRuns`, the standalone instruction is a nontrapping attempt. -/
def EngineRunReplySiteSrc : Prop :=
  ∀ {h j w idx q i finish events run joint b req weights loaded past s mid next}
    {jr : KernelData.UserExecution j.external run.tid} {sr : KernelData.UserExecution s.external run.tid},
    Invariant installed h j w → SourceFacts h j → Recorded h idx q run joint →
    Current h idx q run.tid → childExecutable j run.tid = some 4 →
    runqLaunch gateElf b req weights run loaded →
    ProjectionPrefix run joint loaded run.steps past s → NextSource run past j s →
    j.external.userExecution? run.tid = some jr → Attempt.run P j jr i = .syscall mid →
    s.external.userExecution? run.tid = some sr →
    (∃ smid, Attempt.run P s sr i = .completed smid ∨ Attempt.run P s sr i = .syscall smid) →
    Engine.step P j (.run i) = .next finish events →
    Engine.step P s (.run i) = .next next events →
    RunSuccess run.tid run.sink soloPorts.sink (LiveOpen run.tid 7) finish next →
    ∀ (ref : KernelData.PendingSyscall finish.external run.tid), ChildEngineEntry ref.entry →
      ∃ st, ChildSyscallSiteSrc run loaded finish next ref.task st ref.entry

/-- H0 after a matched run, with `origin := .afterRun`. The resources hold at the run's
recorded source (the input bytes by `NextSource.input`, the engine being in user mode) and the
two nontrapping instructions keep the file tables, the pipes and the open descriptions. -/
theorem engineRunReplySiteSrc (replies : SoloSiteReplies)
    (safe : Llama2c.PrefixConfined engineElf) : EngineRunReplySiteSrc := by
  intro h j w idx q i finish events run joint b req weights loaded past s mid next jr sr inv src rec cur engine
    launch pre source reg ran sreg spass js ss post ref policy
  obtain ⟨st,site⟩ := engineRunReplySiteAt replies safe inv src rec cur engine launch pre source reg ran js ss post ref policy
  have row := TaskAt.lookup jr.toTaskAt
  have user := Procs.user_of_isUser jr.user
  have before : SiteResources run j s :=
    ⟨recordedTargets inv src rec cur launch pre source row (by rw [Task.exitWork,user]),
      source.input _ row (.inl user),
      recordedInputWriter replies safe inv src rec cur launch pre source row (by rw [Task.exitWork,user])⟩
  have after := before.carry (nontrappingRows run.tid reg ⟨mid,.inr ran⟩ js) (nontrappingRows run.tid sreg spass ss)
  exact ⟨st,⟨site,.afterRun ⟨h,w,idx,q,joint,b,req,weights,past,inv,src,rec,cur,launch,pre,source⟩ js ss,
    after.1,after.2.1,after.2.2⟩⟩

/-- The standalone site's completion (the `replies` input above) from solo-frames'
`SoloRawFileFrames`, with `soloBlockedParks`. -/
theorem soloSiteRepliesOf (frames : SoloRawFileFrames) : SoloSiteReplies :=
  soloSiteReplies frames SoloBlockedParks.soloBlockedParks

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
