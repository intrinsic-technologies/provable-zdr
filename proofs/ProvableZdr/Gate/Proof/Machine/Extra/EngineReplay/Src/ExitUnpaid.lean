import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ExitNotify
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ExitJoint
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SoloGroupStatus
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SrcPremises
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.ExitingSinkProof
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.ExitReply
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SoloExitReady

/-! # The unpaid exit stages

While the standalone exit is not yet paid the two event logs agree, and both kernels hold the
same staged exit work (`NextSource.exitWork`). A joint stage reply is then matched by a silent solo
schedule of the exiting task, followed by the same stage reply. Cleanup and release are silent on
both sides, and notification publishes the same exit on both sides.

`UnpaidSetup` bundles everything one stage consumes. `exitStageUnpaidOf` builds it from the
binders of `Src.ExitStageUnpaidSrc` and dispatches on the stage. The three stages are
`exitCleanupUnpaid`, `exitReleaseUnpaid` and `exitNotifyUnpaid`. They are independent.

The joint inputs not in the binders are two named history facts, `exitNotInSteps` (X1) and
`jointGroupStatusAtExit` (J3). The solo inputs come from the solo prefix walks
(`soloExitReady`, `soloIdleAtPrefix`, `soloGroupStatusAtPrefix`). -/
namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUserProofs.EngineProjection LinuxUser.Syscalls

/-- The previous form of X1: the record's own exit is not among its selected events. -/
theorem exitOfTidNotInSteps {h j w i q run joint t} (inv : Invariant installed h j w) (src : SourceFacts h j)
    (rec : Recorded h i q run joint) (cur : Current h i q run.tid)
    (found : j.external.task? run.tid = some t) :
    ∀ status, Event.exit run.tid.toProcessId status ∉ run.steps.flatMap Edge.events := by
  intro status seen
  obtain ⟨e,member,emitted⟩ := List.mem_flatMap.mp seen
  simpa using List.findSome?_eq_none_iff.mp (exitNotInSteps inv src rec cur found e member) _ emitted

/-- S3. While its task is present, the standalone kernel has no queued child notification and
selects at most its own task (`SoloRobust.idle`, `SoloOwners`). -/
theorem soloIdleAtPrefix {b req weights run loaded past s st}
    (launch : runqLaunch gateElf b req weights run loaded) (safe : Llama2c.PrefixConfined engineElf)
    (history : AdmittedEdges loaded past s) (prior : ∀ e ∈ past, Ladder.exitStatus? e.events = none)
    (found : s.external.task? run.tid = some st) :
    s.external.notifyingChild = none ∧ (s.external.current = none ∨ s.external.current = some run.tid) := by
  obtain ⟨clear,selects⟩ := (soloRobustAtPrefixOf launch safe history prior).idle ⟨_,_,found⟩
  refine ⟨clear,?_⟩
  cases sel : s.external.current with
  | none => exact .inl rfl
  | some x =>
    obtain ⟨t,row⟩ := selects x sel
    obtain ⟨rfl,_⟩ := (soloFactsAtPrefix launch safe history prior).1.owner x t row
    exact .inr rfl

/-- S4. A staged standalone exit carries its group's committed status. -/
theorem soloGroupStatusAtPrefix {b req weights run loaded past s st work}
    (launch : runqLaunch gateElf b req weights run loaded) (safe : Llama2c.PrefixConfined engineElf)
    (history : AdmittedEdges loaded past s) (prior : ∀ e ∈ past, Ladder.exitStatus? e.events = none)
    (found : s.external.task? run.tid = some st) (phase : st.phase = .exiting work) :
    ((s.external.process? st.process).bind (·.groupExit)).getD work.status = work.status :=
  soloGroupStatusAtPrefixOf launch safe history prior found phase

/-- The standalone source once its exiting task is selected. -/
def soloSelected (tid : Tid) (s : KernelState) : KernelState :=
  {s with external := {s.external with current := some tid}}

/-- Everything one unpaid stage reply consumes, at the joint source `j` and the solo source `s`. -/
structure UnpaidSetup (h : List Edge) (j : KernelState) (w : Cursor) (i : Nat) (q : Attempt) (run : ChildRun)
    (joint : KernelState) (b : BootInput) (req weights : ByteArray) (loaded : KernelState)
    (past : List Edge) (s : KernelState) (t : Task) (work : Task.ExitWork) : Prop where
  inv : Invariant installed h j w
  src : SourceFacts h j
  record : Recorded h i q run joint
  cur : Current h i q run.tid
  launch : runqLaunch gateElf b req weights run loaded
  prefix_ : ProjectionPrefix run joint loaded run.steps past s
  source : NextSource run past j s
  same : run.steps.flatMap Edge.events = past.flatMap Edge.events
  live : ∀ e ∈ past, Ladder.exitStatus? e.events = none
  child : run.tid ≠ pid1
  current : j.external.current = some run.tid
  found : j.external.task? run.tid = some t
  phase : t.phase = .exiting work
  /-- Joint cleanup reads: no robust list, no startup store, private memory. -/
  robust : t.robustHead = 0
  store : work.childTidStore = none
  privateSpace : Exit.mmShared j.external run.tid t = false
  /-- J3. -/
  code : ((j.external.process? t.process).bind (·.groupExit)).getD work.status = work.status
  /-- Joint release reads (`EngineReleaseFiles`). -/
  releaseFiles : work.stage ≠ .notify → ∃ table reader file,
    ChildReleaseFiles (VM.finishExitStage j.external run.tid work .notify) t table reader file run.sink
  /-- The joint sink at the source is the solo sink (`current_record_sink`). -/
  sink : Llama2c.pipeBytes j run.sink = Llama2c.pipeBytes s soloPorts.sink
  /-- The solo task holds the same staged work and is ready for its stage. -/
  solo : ∃ st, s.external.task? run.tid = some st ∧ st.phase = .exiting work ∧
    SoloExitReady s.external run.tid st work ∧
    ((s.external.process? st.process).bind (·.groupExit)).getD work.status = work.status
  /-- A silent solo schedule selects the exiting task. A match from the selected source is a
  match from `s` with the same events. -/
  lift : ∀ {seen e piece u}, EdgeMatch run.tid run.sink soloPorts.sink seen e (soloSelected run.tid s) piece u →
    ∃ piece', EdgeMatch run.tid run.sink soloPorts.sink seen e s piece' u ∧
      piece'.flatMap Edge.events = piece.flatMap Edge.events

/-- One unpaid stage reply advances the record's walk. -/
def StageUnpaid (stage : Task.ExitStage) : Prop :=
  ∀ {h j w answers finish events i q run joint b req weights loaded past s t work},
    UnpaidSetup h j w i q run joint b req weights loaded past s t work → work.stage = stage →
    Engine.step P j (.reply answers) = .next finish events →
    ∃ past' next,
      ProjectionPrefix {run with steps := run.steps ++ [⟨j,.reply answers,finish,events⟩]} joint loaded
        (run.steps ++ [⟨j,.reply answers,finish,events⟩]) past' next ∧
      NextSource {run with steps := run.steps ++ [⟨j,.reply answers,finish,events⟩]} past' finish next

/-- Both edges reply to the same exit stage. -/
theorem exitingEntry {tid : Tid} {je se : Edge} {t st work}
    (jf : je.before.external.task? tid = some t) (jp : t.phase = .exiting work)
    (sf : se.before.external.task? tid = some st) (sp : st.phase = .exiting work) :
    KernelEntry tid je se := by
  unfold KernelEntry
  change (match (je.before.external.task? tid).map Task.phase, (se.before.external.task? tid).map Task.phase with
    | some (.syscall x), some (.syscall y) | some (.blocked x _), some (.blocked y _) => x = y
    | some (.exiting x), some (.exiting y) => x = y
    | some (.trapped x), some (.trapped y) => x = y
    | _, _ => _)
  simp only [jf,sf,Option.map_some,jp,sp]

/-- The next source after an unpaid stage that leaves the joint task exiting with work that the
standalone task also holds. Every other field is vacuous, and the ledger stays equal. -/
theorem unpaidExitSource {run : ChildRun} {past u v t w} {e : Edge}
    (row : u.external.task? run.tid = some t) (phase : t.phase = .exiting w)
    (solo : (v.external.task? run.tid).bind Task.exitWork = some w)
    (same : past.flatMap Edge.events = (run.steps ++ [e]).flatMap Edge.events) :
    NextSource {run with steps := run.steps ++ [e]} past u v := by
  have atU {t'} (found : u.external.task? run.tid = some t') : t' = t :=
    Option.some.inj (found.symm.trans row)
  constructor
  · intro t' found live
    rw [atU found] at live
    simp [Task.exitWork,phase] at live
  · intro t' found active
    rw [atU found,phase] at active
    rcases active with nope | ⟨_,nope⟩ | ⟨_,nope⟩ <;> cases nope
  · intro pending
    obtain ⟨found,ph,_⟩ := Contracts.Attempt.ref_task pending
    rw [atU found,phase] at ph
    cases ph
  · intro t' entry found waits
    rw [atU found,phase] at waits
    rcases waits with ⟨_,eq⟩ | ⟨_,eq⟩ <;> cases eq
  · intro t' cause found ph
    rw [atU found,phase] at ph
    cases ph
  · intro t' found user
    rw [atU found,phase] at user
    rcases user with nope | ⟨_,nope⟩ <;> cases nope
  · intro t' w' found ph
    rw [atU found,phase] at ph
    cases ph
    exact .inl solo
  · intro last status _ paid
    have sizes := congrArg List.length (same.symm.trans paid)
    simp at sizes
  · intro t' found live
    rw [atU found] at live
    simp [Task.exitWork,phase] at live
  · intro t' found live
    rw [atU found] at live
    simp [Task.exitWork,phase] at live

/-- Copy of `ExitSource.cleanupRow` (private there). Entering or completing cleanup updates only
the departing task's phase. -/
theorem unpaidCleanupRow {k tid t work}
    (found : k.task? tid = some t) {next : Task.ExitWork}
    (code : ((k.process? t.process).bind (·.groupExit)).getD work.status = work.status)
    (update : next = if work.pfExiting then {work with stage := .release} else
      {work with pfExiting := true}) (id : Tid) :
    (afterCleanup k tid t work).task? id =
      if tid = id then some {t with phase := .exiting next} else k.task? id := by
  subst next
  unfold afterCleanup
  simp only [code]
  change (k.modifyTask tid _).task? id = _
  rw [task?_modifyTask]
  simp only [found,Option.map_some]

/-- Both kernels take the same silent cleanup substage. -/
theorem exitCleanupUnpaid : StageUnpaid .cleanup := by
  intro h j w answers finish events i q run joint b req weights loaded past s t work σ stage step
  obtain ⟨st,sfound,sphase,⟨_,_,sready⟩,scode⟩ := σ.solo
  simp only [stage] at sready
  obtain ⟨sstore,srobust,sshared⟩ := sready
  have packet := cleanup_packet (p := P) σ.current σ.found σ.phase stage σ.store σ.robust σ.privateSpace answers
  rw [step] at packet
  split at packet <;> try contradiction
  rename_i empty
  subst empty
  obtain ⟨rfl,rfl⟩ := Step.Result.next.inj packet
  let s' := soloSelected run.tid s
  have sfound' : s'.external.task? run.tid = some st := sfound
  have sstep := cleanup_packet (p := P) (s := s') rfl sfound' sphase stage sstore srobust sshared []
  simp only [ite_true] at sstep
  let next : Task.ExitWork := if work.pfExiting then {work with stage := .release} else {work with pfExiting := true}
  let e : Edge := ⟨j,.reply [],{j with external := afterCleanup j.external run.tid t work},[]⟩
  have same : SameChildStep run.tid run.sink soloPorts.sink e
      ⟨s',e.decision,{s' with external := afterCleanup s'.external run.tid st work},[]⟩ := by
    refine ⟨rfl,?_,rfl,σ.sink,σ.sink,?_⟩
    · change (_ || (_ && _)) = true
      simp [s',soloSelected]
    · exact exitingEntry σ.found σ.phase sfound' sphase
  obtain ⟨piece,m,log⟩ := σ.lift (EdgeMatch.paired (seen := past.flatMap Edge.events) sstep same)
  obtain ⟨_,procs⟩ := σ.src.machine.procs
  have p := σ.prefix_.advance σ.live ⟨procs.noNotification,procs.noNotification⟩
    (by simp [e,ChildSink.selected,σ.current]) step m σ.sink (.equal (by rw [log]; rfl))
  refine ⟨_,_,⟨p.history,p.sink,p.ledger,p.ends⟩,?_⟩
  refine unpaidExitSource (t := {t with phase := .exiting next}) (w := next) ?_ rfl ?_ ?_
  · simpa only [ite_true] using unpaidCleanupRow (next := next) σ.found σ.code rfl run.tid
  · change ((afterCleanup s'.external run.tid st work).task? run.tid).bind Task.exitWork = _
    rw [unpaidCleanupRow (next := next) sfound' scode rfl run.tid]
    simp [Task.exitWork]
  · simp [List.flatMap_append,σ.same,log]

/-- Copy of `ExitSource.releaseProcs` (private there). Recover both the process invariant and the
unchanged process table from the accepted release handler, including its stack-growth wrapper. -/
theorem unpaidReleaseProcs {j u : KernelState} {tid t work ans events tracked}
    (mi : MachineInv j) (old : Procs.Facts j.external tracked) (current : j.external.current = some tid)
    (found : j.external.task? tid = some t) (phase : t.phase = .exiting work) (stage : work.stage = .release)
    (actual : Engine.step P j (.reply ans) = .next u events) :
    Procs.Facts u.external tracked ∧ u.external.processes = j.external.processes := by
  obtain ⟨ref,lookup,same⟩ := taskAt?_of_task? found
  have pending : j.external.pendingSyscall? tid = none := by
    simp [KernelData.pendingSyscall?,lookup,same,phase,Task.Phase.syscallEntry?]
  cases ran : runOutcome j.external ans (advanceExit work) (Engine.cpuInfo P) with
  | error stop => cases stop <;> simp [Engine.step,current,pending,found,phase,ran,Step.Result.ofStop] at actual
  | ok r =>
    have done_ : Engine.completeSyscall P j tid r = .next u events := by
      simpa [Engine.step,current,pending,found,phase,ran] using actual
    obtain ⟨last,accepted,eq⟩ := Walk.runOutcome_ok ran
    let stable (k : KernelData) := Procs.HandlerState tracked k ∧ OnlyVsockSockets k ∧
      k.current = some tid ∧ k.task? tid = some t ∧ k.processes = j.external.processes
    have kept : r.outcome = .exits ∧ Procs.Facts last.kernel tracked ∧ last.kernel.processes = j.external.processes := by
      apply Walk.retry_exit (P := stable) (Q := fun v k => v = .exits ∧ Procs.Facts k tracked ∧ k.processes = j.external.processes)
        (body := Exit.advance work) _ _ _ accepted
      · intro k id start count perm kind h
        refine ⟨h.1.grow id start count perm kind,?_⟩
        unfold StackGrowth.grow
        split <;> exact h.2
      · intro ctx endState val h raw
        obtain ⟨exits,kept,_,_,groups⟩ := Procs.exit_release_body h.1 h.2.1 h.2.2.1 h.2.2.2.1 phase stage raw
        exact ⟨exits,kept.facts,groups.trans h.2.2.2.2⟩
      · exact ⟨Procs.HandlerState.of_machine mi old,mi.sockets,current,found,rfl⟩
    rw [(completeSyscall_exits kept.1 done_).1,eq]
    exact kept.2

/-- The standalone release reply of the selected exiting task, alone and with quiet files. -/
theorem soloReleaseStep {s : KernelState} {tid st work}
    (cur : s.external.current = some tid) (row : s.external.task? tid = some st)
    (one : s.external.tasks.toList = [(tid,st)]) (phase : st.phase = .exiting work)
    (stage : work.stage = .release) (wait : work.wait = none)
    (files : VM.TerminalFilesQuiet s.external st.fileTable) :
    Engine.step P s (.reply []) = .next {s with external := VM.finishExitStage s.external tid work .notify} [] :=
  VM.engine_exit_stage s tid st work ⟨.exits,VM.finishExitStage s.external tid work .notify,[]⟩ [] cur row phase
    (VM.exit_release_alone _ _ _ _ _ cur row phase stage one) rfl rfl
    (by simp [VM.finishExitStage_task,row,Task.exitWork]) (VM.areasKept_of_memory rfl rfl)

/-- Both kernels release their descriptors silently. -/
theorem exitReleaseUnpaid : StageUnpaid .release := by
  intro h j w answers finish events i q run joint b req weights loaded past s t work σ stage step
  obtain ⟨st,sfound,sphase,⟨one,wait,sfiles⟩,_⟩ := σ.solo
  simp only [stage] at sfiles
  obtain ⟨table,reader,file,files⟩ := σ.releaseFiles (by rw [stage]; nofun)
  have mi := σ.src.machine
  obtain ⟨_,old⟩ := mi.procs
  have procs := (unpaidReleaseProcs mi old σ.current σ.found σ.phase stage step).1
  obtain ⟨rfl,rfl,kept,_,_,workAt⟩ := release_reply_frame σ.current σ.found σ.phase stage files step
  obtain ⟨next,row,ex⟩ := Option.bind_eq_some_iff.mp workAt
  have notify : next.phase = .exiting {work with stage := .notify} := by
    cases ph : next.phase <;> simp [Task.exitWork,ph] at ex <;> subst_vars <;> rfl
  let s' := soloSelected run.tid s
  have sfound' : s'.external.task? run.tid = some st := sfound
  have sstep := soloReleaseStep (s := s') rfl sfound' one sphase stage wait sfiles
  let e : Edge := ⟨j,.reply [],finish,[]⟩
  have output : Llama2c.pipeBytes finish run.sink = Llama2c.pipeBytes s' soloPorts.sink := by
    simp only [Llama2c.pipeBytes,kept]
    exact σ.sink
  have same : SameChildStep run.tid run.sink soloPorts.sink e
      ⟨s',e.decision,{s' with external := VM.finishExitStage s'.external run.tid work .notify},[]⟩ := by
    refine ⟨rfl,?_,rfl,σ.sink,output,?_⟩
    · change (_ || (_ && _)) = true
      simp [s',soloSelected]
    · exact exitingEntry σ.found σ.phase sfound' sphase
  obtain ⟨piece,m,log⟩ := σ.lift (EdgeMatch.paired (seen := past.flatMap Edge.events) sstep same)
  have p := σ.prefix_.advance σ.live ⟨old.noNotification,procs.noNotification⟩
    (by simp [e,ChildSink.selected,σ.current]) step m output (.equal (by rw [log]; rfl))
  refine ⟨_,_,⟨p.history,p.sink,p.ledger,p.ends⟩,?_⟩
  refine unpaidExitSource row notify ?_ (by simp [List.flatMap_append,σ.same,log])
  change ((VM.finishExitStage s'.external run.tid work .notify).task? run.tid).bind Task.exitWork = _
  simp [VM.finishExitStage_task,sfound',Task.exitWork]

/-- Both kernels retire the task and publish the same exit. The new source is `retiredSource`. -/
theorem exitNotifyUnpaid (safe : Llama2c.PrefixConfined engineElf) : StageUnpaid .notify := by
  intro h j w answers finish events i q run joint b req weights loaded past s t work σ stage step
  have mi := σ.src.machine
  obtain ⟨rfl,rfl,gone,clear⟩ := jointUnpaidNotify mi σ.child σ.current σ.found σ.phase stage σ.code step
  obtain ⟨_,pipes,_⟩ := retirement_reply_frame σ.current σ.found σ.phase stage (lastThread mi σ.child σ.found σ.code) step
  obtain ⟨st,sfound,sphase,⟨one,_,ready⟩,code⟩ := σ.solo
  simp only [stage] at ready
  obtain ⟨ordinary,proc,group⟩ := ready
  rw [group] at code
  let s' := soloSelected run.tid s
  have sfound' : s'.external.task? run.tid = some st := sfound
  have hist := σ.prefix_.history.admitted
  have leader := ((soloFactsAtPrefix σ.launch safe hist σ.live).1.owner _ _ sfound).2
  let schedule : Edge := ⟨j,.schedule run.tid,j,[]⟩
  obtain ⟨inst,mInst,silent⟩ := σ.lift (seen := []) (e := schedule) (.schedule s' rfl rfl rfl)
  have psafe := safe _ _ _ _ _ _ _ _ σ.launch.2.1
  obtain ⟨v,solo,vpipes⟩ := soloUnpaidNotify (s := s') rfl sfound' one sphase stage ordinary group code
    (noGapAfterInstall psafe hist σ.live mInst.admitted silent)
  rw [leader] at solo
  let e := Edge.mk j (.reply []) finish [.exit run.tid.toProcessId work.status]
  have output : Llama2c.pipeBytes finish run.sink = Llama2c.pipeBytes v soloPorts.sink := by
    simp only [Llama2c.pipeBytes,KernelData.pipe?,pipes,vpipes]
    exact σ.sink
  have same : SameChildStep run.tid run.sink soloPorts.sink e ⟨s',e.decision,v,e.events⟩ := by
    refine ⟨rfl,?_,rfl,σ.sink,output,?_⟩
    · change (_ || (_ && _)) = true
      simp [s',soloSelected]
    · exact exitingEntry σ.found σ.phase sfound' sphase
  obtain ⟨piece,m,log⟩ := σ.lift (EdgeMatch.paired (seen := past.flatMap Edge.events) solo same)
  have p := σ.prefix_.advance σ.live clear (by simp [e,ChildSink.selected,σ.current]) step m output
    (.equal (by rw [log]; rfl))
  refine ⟨_,_,⟨p.history,p.sink,p.ledger,p.ends⟩,retiredSource gone ?_⟩
  simp [List.flatMap_append,σ.same,log,e]

/-- Copy of `KernelStop.separate_mm` (private there). Joint tasks have pairwise distinct spaces. -/
theorem jointPrivateSpace {h s w tid t} (inv : Invariant installed h s w) (mi : MachineInv s)
    (found : s.external.task? tid = some t) : Exit.mmShared s.external tid t = false := by
  apply List.any_eq_false.mpr
  rintro ⟨id,other⟩ member
  by_cases same : id = tid
  · simp [same]
  · have row : s.external.task? id = some other := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp member
    simp [KernelStop.separate_spaces inv mi same row found]

/-- An idle standalone kernel with no queued notification selects its exiting task silently. -/
theorem soloLift {tid left right seen e s st work piece u}
    (idle : s.external.notifyingChild = none ∧ (s.external.current = none ∨ s.external.current = some tid))
    (found : s.external.task? tid = some st) (phase : st.phase = .exiting work)
    (m : EdgeMatch tid left right seen e (soloSelected tid s) piece u) :
    ∃ piece', EdgeMatch tid left right seen e s piece' u ∧
      piece'.flatMap Edge.events = piece.flatMap Edge.events := by
  rcases idle with ⟨clear,none_ | selected⟩
  · have step : Engine.step P s (.schedule tid) = .next (soloSelected tid s) [] :=
      VM.engine_schedule_exiting s tid st work none_ clear found phase
    exact ⟨_,.install step rfl m,by simp⟩
  · have same : soloSelected tid s = s := by
      unfold soloSelected
      rw [← selected]
    exact ⟨piece,same ▸ m,rfl⟩

/-- The unpaid exit stage from the per-stage steps. The engine leaf is `safe`, and the
source-local premises are `ParentTurnKeepsSink` and `EngineReleaseFiles`. -/
theorem exitStageUnpaidOf (keeps : ParentTurnKeepsSink) (files : EngineReleaseFiles)
    (safe : Llama2c.PrefixConfined engineElf) : ExitStageUnpaidSrc := by
  intro h j w answers finish events i q run joint b req weights loaded past s t work
    inv src rec cur launch pre source same current found phase step
  have mi := src.machine
  have lo := ((inv.endpoint.refined.attempts.processes i q rec.attempt).child run.tid rec.channels.1).1
  have child : run.tid ≠ pid1 := by intro eq; rw [eq] at lo; exact Nat.lt_irrefl 1 lo
  have quiet := exitNotInSteps inv src rec cur found
  have live : ∀ e ∈ past, Ladder.exitStatus? e.events = none := by
    intro e member
    apply List.findSome?_eq_none_iff.mpr
    intro ev emitted
    have observed : ev ∈ run.steps.flatMap Edge.events :=
      same ▸ List.mem_flatMap.mpr ⟨e,member,emitted⟩
    obtain ⟨x,inSteps,seen⟩ := List.mem_flatMap.mp observed
    exact List.findSome?_eq_none_iff.mp (quiet x inSteps) ev seen
  have history := pre.history.admitted
  obtain ⟨robust,stores⟩ := src.extra.stop.exitWork run.tid t found
  have store : work.childTidStore = none := stores work (by simp [Task.exitWork,phase])
  have soloWork : (s.external.task? run.tid).bind Task.exitWork = some work := by
    rcases source.exitWork t work found phase with held | paid
    · exact held
    · exact (exitOfTidNotInSteps inv src rec cur found work.status (same ▸ paid)).elim
  obtain ⟨st,sfound,sex⟩ := Option.bind_eq_some_iff.mp soloWork
  have sphase : st.phase = .exiting work := by
    cases ph : st.phase <;> simp [Task.exitWork,ph] at sex <;> subst_vars <;> rfl
  have idle := soloIdleAtPrefix launch safe history live sfound
  have setup : UnpaidSetup h j w i q run joint b req weights loaded past s t work :=
    { inv, src, record := rec, cur, launch, prefix_ := pre, source, same, live, child, current, found, phase,
      robust, store
      privateSpace := jointPrivateSpace inv mi found
      code := jointGroupStatusAtExit inv src rec cur current found phase
      releaseFiles := files inv src rec cur found phase
      sink := (current_record_sink keeps inv src rec cur found).symm.trans pre.sink
      solo := ⟨st,sfound,sphase,soloExitReady launch safe history live sfound sphase,
        soloGroupStatusAtPrefix launch safe history live sfound sphase⟩
      lift := soloLift idle sfound sphase }
  cases stage : work.stage with
  | cleanup => exact exitCleanupUnpaid setup stage step
  | release => exact exitReleaseUnpaid setup stage step
  | notify => exact exitNotifyUnpaid safe setup stage step

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
