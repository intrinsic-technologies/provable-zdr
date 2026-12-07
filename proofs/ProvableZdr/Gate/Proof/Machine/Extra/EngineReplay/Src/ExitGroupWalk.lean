import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SrcPremises
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ExitGroupPacket
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SoloGroupExit
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.NetworkPackets
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SoloFatalStart
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Storage
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ExitGroupInline
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SinkFiles

/-!
# `exit_group` replies of the engine: the walk of the current record

`exitGroupWalk` supplies `ExitGroupWalkSrc`. Its binders include the caller's engine image, which
gives the caller's quiet signal queue and uncommitted group (`callerAlive`). The walk splits on
the accepted packet (`exitGroupPacketAt`):
- `exitGroupYield` (G1): `[.yield]`. Both sides stage the same exit work and emit nothing; the
  ledger stays `.equal`.
- `exitGroupInline` (G2): `[.value run.tid.val]`. Both sides run every stage inline and publish
  the same exit; the logs stay equal (`.equal`) and the new source is `retiredSource`.

G2's joint release needs the engine's descriptor 0 on the input pipe (`ExitGroupEngineInput`, the
`stdin` field of `EngineInput`): with PID 1's reader on the sink and the launch's distinct
pipes, no engine descriptor shares the reader, so the release is silent.
-/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserPrelude LinuxUserProofs
open LinuxUserProofs.EngineProjection LinuxUserProofs.VM LinuxUser.Syscalls Extra.ChildTrack

/-- The walk at one accepted answer packet. -/
def ExitGroupWalkAt (packet : Tid → List Syscalls.Answer → Prop) : Prop :=
  ∀ {h j w answers finish events i q run joint b req weights loaded past s t saved},
    Invariant installed h j w → SourceFacts h j → Recorded h i q run joint →
    Current h i q run.tid → runqLaunch gateElf b req weights run loaded →
    ProjectionPrefix run joint loaded run.steps past s → NextSource run past j s →
    j.external.current = some run.tid → j.external.task? run.tid = some t → t.phase = .syscall saved →
    (Engine.syscallNumber saved.context).toNat = Llama2c.SYS_exit_group →
    childExecutable j run.tid = some 4 → packet run.tid answers →
    Engine.step P j (.reply answers) = .next finish events →
    ∃ past' next,
      ProjectionPrefix {run with steps := run.steps ++ [⟨j,.reply answers,finish,events⟩]} joint loaded
        (run.steps ++ [⟨j,.reply answers,finish,events⟩]) past' next ∧
      NextSource {run with steps := run.steps ++ [⟨j,.reply answers,finish,events⟩]} past' finish next

/-! ## Facts at the source -/

/-- Copy of `EntryProgress.noFiltersAtEntry` (private there). A pending standalone call has no
seccomp filter. -/
theorem soloNoFilters {loaded s tid ports past}
    (safe : Llama2c.PrefixSafe loaded tid ports) (archive : AdmittedEdges loaded past s)
    (live : ∀ e ∈ past, Ladder.exitStatus? e.events = none) (ref : KernelData.PendingSyscall s.external tid) :
    ref.task.seccompFilters = [] := by
  have state := (extend_solo_prefix archive live []).1
  simp only [List.append_nil,Ladder.trace] at state
  have stateSafe := (ProvableZdr.Gate.LinuxLemmas.prefix_state safe (past.map Edge.decision))
  rw [state] at stateSafe
  exact (stateSafe.completions tid ref.task (pendingSyscall_lookup ref).2.1).1

/-- Both kernels at an engine `exit_group` call of the current record, with the engine image. -/
structure GroupSite (run : ChildRun) (loaded j s : KernelState) (past : List Edge) (t : Task)
    (saved : SyscallEntry) : Type where
  off : run.tid ≠ pid1
  positive : 0 < run.tid.val
  live : ∀ e ∈ past, Ladder.exitStatus? e.events = none
  hist : AdmittedEdges loaded past s
  current : j.external.current = some run.tid
  found : j.external.task? run.tid = some t
  phase : t.phase = .syscall saved
  number : Engine.syscallNumber saved.context = ExitGroup.number
  joint : ExitGroupPacket.ExitCaller j.external run.tid t
  quiet : t.signalPending = false
  filters : t.seccompFilters = []
  clean : joint.proc.groupExit = none
  noNotify : j.external.notifyingChild = none
  st : Task
  solo : ExitGroupPacket.ExitCaller s.external run.tid st
  sphase : st.phase = .syscall saved
  sfilters : st.seccompFilters = []
  sclean : solo.proc.groupExit = none
  one : s.external.tasks.toList = [(run.tid,st)]
  sordinary : st.process ≠ .namespaceInit
  sleader : st.process = run.tid.toProcessId
  sink : Llama2c.pipeBytes j run.sink = Llama2c.pipeBytes s soloPorts.sink

/-- The quiet signal queue and the uncommitted group of the engine caller. -/
theorem callerAlive {h j w} {run : ChildRun} {t saved} (inv : Invariant installed h j w) (src : SourceFacts h j)
    (off : run.tid ≠ pid1) (found : j.external.task? run.tid = some t) (phase : t.phase = .syscall saved)
    (image : childExecutable j run.tid = some 4) : t.signalPending = false ∧ Unkilled j run.tid := by
  have live : t.exitWork = none := by simp [Task.exitWork,phase]
  have awake : ∀ ctx, t.phase ≠ .parked ctx := by intro ctx eq; rw [phase] at eq; cases eq
  obtain ⟨i,q,run',joint',b,req,weights,loaded,who,rec,cur,_,_⟩ :=
    src.extra.replay.locateAwake off found live image awake
  have found' : j.external.task? run'.tid = some t := who ▸ found
  have image' : childExecutable j run'.tid = some 4 := who ▸ image
  have cur' : Current h i q run'.tid := who ▸ cur
  exact ⟨currentEngineQuiet inv src rec cur' found' live image',
    src.extra.replay.unkilled off found live image awake⟩

/-- Build the site from the binders of the walk. -/
theorem groupSite {h j w run joint b req weights loaded past s t saved}
    (safe : Llama2c.PrefixConfined engineElf)
    (inv : Invariant installed h j w) (src : SourceFacts h j) (launch : runqLaunch gateElf b req weights run loaded)
    (pre : ProjectionPrefix run joint loaded run.steps past s) (source : NextSource run past j s)
    (current : j.external.current = some run.tid) (found : j.external.task? run.tid = some t)
    (phase : t.phase = .syscall saved)
    (number : (Engine.syscallNumber saved.context).toNat = Llama2c.SYS_exit_group)
    (image : childExecutable j run.tid = some 4) : Nonempty (GroupSite run loaded j s past t saved) := by
  have mi := src.machine
  have lo := launch.2.1.child.1
  have off : run.tid ≠ pid1 := fun eq => (Nat.ne_of_gt lo) (congrArg Tid.val eq)
  have jlive : t.exitWork = none := by simp [Task.exitWork,phase]
  have live := source.live t found jlive
  have hist := pre.history.admitted
  obtain ⟨quiet,alive⟩ := callerAlive inv src off found phase image
  obtain ⟨_,facts⟩ := mi.procs
  obtain ⟨p,group⟩ := Procs.row_process facts.tasks found
  have leader : t.process = run.tid.toProcessId := facts.leaders _ _ found
  have ordinary : t.process ≠ .namespaceInit :=
    fun eq => (Nat.ne_of_gt lo) (congrArg ProcessId.val (leader.symm.trans eq))
  have clean : p.groupExit = none := by
    have at_ : j.external.process? run.tid.toProcessId = some p := leader ▸ group
    simp [Unkilled,at_] at alive
    exact alive.1.1
  let jc : ExitGroupPacket.ExitCaller j.external run.tid t :=
    ⟨p,current,found,group,Procs.ExitGroupCall.members facts.leaders found,
      by simp [ProcessId.requireNotGlobalInit,ordinary]⟩
  obtain ⟨soloAt,related,_⟩ := ChildMode.syscall_rel (saved := saved)
    (source.context t found (.inr (.inr ⟨saved,phase⟩))) (by simp [found,phase])
  obtain ⟨st,sfound,sphase⟩ : ∃ st, s.external.task? run.tid = some st ∧ st.phase = .syscall saved := by
    cases row : s.external.task? run.tid with
    | none => rw [row] at soloAt; cases soloAt
    | some st => rw [row] at soloAt; exact ⟨st,rfl,Option.some.inj soloAt⟩
  have scurrent : s.external.current = some run.tid := related.ext.soloSelected
  have psafe := safe _ _ _ _ _ _ _ _ launch.2.1
  obtain ⟨owners,_,_⟩ := soloFactsAtPrefix launch safe hist live
  have sleader := (owners.owner _ _ sfound).2
  have sordinary : st.process ≠ .namespaceInit :=
    fun eq => (Nat.ne_of_gt lo) (congrArg ProcessId.val (sleader.symm.trans eq))
  obtain ⟨sp,sgroup,_⟩ := owners.group st sfound
  have one := owners.singleton sfound
  have sclean : sp.groupExit = none :=
    soloGroupLiveOfReplies soloGroupReplies launch safe hist live st sfound
      (by simp [Task.exitWork,sphase]) sp sgroup
  let sc : ExitGroupPacket.ExitCaller s.external run.tid st :=
    ⟨sp,scurrent,sfound,sleader ▸ sgroup,by simp [KernelData.threadsInOrder,one],
      by simp [ProcessId.requireNotGlobalInit,sordinary]⟩
  obtain ⟨ref,_,task,_⟩ := pendingSyscall?_of scurrent sfound sphase
  have sfilters : st.seccompFilters = [] := task ▸ soloNoFilters psafe hist live ref
  exact ⟨{
    off := off, positive := by omega, live := live, hist := hist, current := current, found := found,
    phase := phase, number := BitVec.eq_of_toNat_eq number, joint := jc, quiet := quiet,
    filters := mi.seccomp _ _ found, clean := clean, noNotify := facts.noNotification, st := st,
    solo := sc, sphase := sphase, sfilters := sfilters, sclean := sclean, one := one,
    sordinary := sordinary, sleader := sleader, sink := related.ext.sink }⟩

/-- The two saved entries agree at a paired `exit_group` reply. -/
theorem syscallEntry {tid : Tid} {je se : Edge} {t st entry}
    (jf : je.before.external.task? tid = some t) (jp : t.phase = .syscall entry)
    (sf : se.before.external.task? tid = some st) (sp : st.phase = .syscall entry) :
    KernelEntry tid je se := by
  unfold KernelEntry
  change (match (je.before.external.task? tid).map Task.phase, (se.before.external.task? tid).map Task.phase with
    | some (.syscall x), some (.syscall y) | some (.blocked x _), some (.blocked y _) => x = y
    | some (.exiting x), some (.exiting y) => x = y
    | some (.trapped x), some (.trapped y) => x = y
    | _, _ => _)
  simp only [jf,sf,Option.map_some,jp,sp]

/-- Copy of `TrapWalk.stagedSource` (private there). Both kernels hold the same staged exit work
and the logs agree. -/
theorem stagedExitSource {run past j solo t work}
    (row : j.external.task? run.tid = some t) (phase : t.phase = .exiting work)
    (staged : (solo.external.task? run.tid).bind Task.exitWork = some work)
    (equal : run.steps.flatMap Edge.events = past.flatMap Edge.events) : NextSource run past j solo := by
  have atWork {other} (found : j.external.task? run.tid = some other) : other.phase = .exiting work :=
    Option.some.inj (row.symm.trans found) ▸ phase
  constructor
  · intro other found live
    simp [Task.exitWork,atWork found] at live
  · intro other found active
    rw [atWork found] at active
    rcases active with nope | ⟨_,nope⟩ | ⟨_,nope⟩ <;> contradiction
  · intro pending
    obtain ⟨found,ph,_⟩ := Contracts.Attempt.ref_task pending
    rw [atWork found] at ph
    contradiction
  · intro other entry found waits
    rw [atWork found] at waits
    rcases waits with ⟨_,eq⟩ | ⟨_,eq⟩ <;> contradiction
  · intro other cause found ph
    rw [atWork found] at ph
    contradiction
  · intro other found user
    rw [atWork found] at user
    rcases user with nope | ⟨_,nope⟩ <;> cases nope
  · intro other w found ph
    cases Task.Phase.exiting.inj ((atWork found).symm.trans ph)
    exact .inl staged
  · intro last status _ paid
    have len := congrArg List.length (equal.trans paid)
    simp at len
  · intro other found live
    simp [Task.exitWork,atWork found] at live
  · intro other found live
    simp [Task.exitWork,atWork found] at live

/-- The storage fields `startGroupExit` keeps. -/
theorem groupExitStored (k : KernelData) (tid : Tid) (task : Task) (proc : LinuxUser.Process)
    (status : ExitStatus) :
    (startGroupExit k tid task proc status).pipes = k.pipes ∧
      (startGroupExit k tid task proc status).notifyingChild = k.notifyingChild := by
  have frame := (KernelFrame.Stored.groupExit k task.process proc status [(tid,task)]).fields
  have pipes := congrArg KernelData.pipes frame
  have notify := congrArg KernelData.notifyingChild frame
  exact ⟨pipes,notify⟩

/-! ## G1: the yielding packet -/

/-- G1. The walk across the yielding packet. Both kernels stage the same exit work and emit no
event; the ledger stays `.equal`. -/
theorem exitGroupYield (safe : Llama2c.PrefixConfined engineElf) :
    ExitGroupWalkAt fun _ answers => answers = [.yield] := by
  intro h j w answers finish events i q run joint b req weights loaded past s t saved
    inv src rec cur launch pre source current found phase number image packet step
  subst packet
  obtain ⟨σ⟩ := groupSite safe inv src launch pre source current found phase number image
  let raw := Engine.syscallArguments saved.context
  let status : ExitStatus := .exited ((raw.arg1.setWidth 32).setWidth 8).toNat
  let work : Task.ExitWork := ⟨status,.cleanup,none,none,false⟩
  -- the joint step
  obtain ⟨r,ran,done_⟩ := ExitGroupInline.groupReplyRuns current found phase σ.filters σ.number step
  rw [ExitGroupPacket.yieldResult σ.joint raw [] (Engine.cpuInfo P)] at ran
  simp only [ite_true] at ran
  cases ran
  obtain ⟨atFinish,rfl,_⟩ := completeSyscall_exits rfl done_
  have jrow := startGroupExit_task j.external run.tid t σ.joint.proc status saved found phase σ.quiet run.tid
  simp only [ite_true,σ.clean,Option.getD_none] at jrow
  obtain ⟨jpipes,jnotify⟩ := groupExitStored j.external run.tid t σ.joint.proc status
  -- the standalone step
  obtain ⟨call,_,_,_⟩ := pendingSyscall?_of current found phase
  obtain ⟨v,ev,soloStep⟩ := source.reply call [.yield] finish [] step
  obtain ⟨rs,sran,sdone⟩ := ExitGroupInline.groupReplyRuns σ.solo.current σ.solo.found σ.sphase σ.sfilters σ.number soloStep
  rw [ExitGroupPacket.yieldResult σ.solo raw [] (Engine.cpuInfo P)] at sran
  simp only [ite_true] at sran
  cases sran
  obtain ⟨atV,rfl,_⟩ := completeSyscall_exits rfl sdone
  obtain ⟨srow,_,_⟩ := soloGroupStart σ.solo.found σ.one (.inr (.inr ⟨saved,σ.sphase⟩)) σ.solo.group status
  obtain ⟨spipes,_⟩ := groupExitStored s.external run.tid σ.st σ.solo.proc status
  -- the paired edge
  let e : Edge := ⟨j,.reply [.yield],finish,[]⟩
  have output : Llama2c.pipeBytes finish run.sink = Llama2c.pipeBytes v soloPorts.sink := by
    simp only [Llama2c.pipeBytes,KernelData.pipe?,atFinish,atV]
    rw [jpipes,spipes]
    exact σ.sink
  have same : SameChildStep run.tid run.sink soloPorts.sink e ⟨s,e.decision,v,[]⟩ := by
    refine ⟨rfl,?_,rfl,σ.sink,output,?_⟩
    · change (_ || (_ && _)) = true
      simp [σ.solo.current]
    · exact syscallEntry found phase σ.solo.found σ.sphase
  have m := EdgeMatch.paired (seen := past.flatMap Edge.events) soloStep same
  have clear : NoChildNotification e := ⟨σ.noNotify,by
    change finish.external.notifyingChild = none
    rw [atFinish,jnotify]
    exact σ.noNotify⟩
  have p := pre.advance σ.live clear (by simp [e,ChildSink.selected,current]) step m output (.equal (by simp [e]))
  refine ⟨_,_,⟨p.history,p.sink,p.ledger,p.ends⟩,?_⟩
  have old := pre.ledger.toExitLedger.live σ.live
  apply stagedExitSource (work := work) (t := {t with
    phase := .exiting work, pendingSignals := [], rseq := none, rseqNotify := false})
  · change finish.external.task? run.tid = _
    rw [atFinish]
    exact jrow
  · rfl
  · change (v.external.task? run.tid).bind Task.exitWork = _
    rw [atV,srow]
    simp [Task.exitWork,stagedWork,σ.sclean,work]
  · simp [List.flatMap_append,old,e]

/-! ## G2: the inline packet -/

/-- The status both kernels publish for the inline packet. -/
def inlineStatus (saved : SyscallEntry) : ExitStatus :=
  .exited ((Engine.syscallArguments saved.context).arg1.setWidth 8).toNat

/-- `EngineInput j run.tid run.source` (`Src/EngineInput.lean`), its
`stdin` field, at a pending engine `exit_group` of the current record: descriptor 0 of the engine
still names the input pipe. -/
def ExitGroupEngineInput : Prop :=
  ∀ {h j w i q run joint t saved}, Invariant installed h j w → SourceFacts h j →
    Recorded h i q run joint → Current h i q run.tid → j.external.current = some run.tid →
    j.external.task? run.tid = some t → t.phase = .syscall saved →
    (Engine.syscallNumber saved.context).toNat = Llama2c.SYS_exit_group →
    childExecutable j run.tid = some 4 →
    ∃ f, descriptorFile? j run.tid 0 = some f ∧ f.target = .pipe run.source

/-- Copy of `sourceNeSink` (`Src/ReplyOutput.lean`, which imports `WiredSrc`). The joint launch
gives the engine distinct input and stdout pipes. -/
theorem sourceApart {b req weights} {run : ChildRun} {loaded joint}
    (launch : runqLaunch gateElf b req weights run loaded) (started : run.jointStart = some joint) :
    run.source ≠ run.sink := by
  have start := launch.2.2
  simp only [started] at start
  obtain ⟨start,_,_,_,_,_,out,_,quiet,_⟩ := start
  intro same
  simp only [descriptorFile?,Option.bind_eq_bind,Option.bind_eq_some_iff] at out
  obtain ⟨_,_,_,_,entry,_,opened⟩ := out
  rw [same,KernelData.pipeHasWriter,List.any_eq_false] at quiet
  have bad := quiet (entry.openFileId,Llama2c.pipeFile run.sink 1)
    (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr opened)
  have writable : (Llama2c.pipeFile run.sink 1).Writable := by
    simp only [OpenFile.Writable,OpenFile.hasFlag,Llama2c.pipeFile]; decide
  simp [Llama2c.pipeFile,OpenTarget.testPipe] at bad
  exact decide_eq_false_iff_not.mp bad writable

/-- Copy of `onlyInitPeer` (private in `EngineReplay.Exit`). The engine's only peer is PID 1. -/
theorem initPeer {s tid t id other} (mi : MachineInv s) (child : tid ≠ pid1)
    (found : s.external.task? tid = some t) (different : id ≠ tid)
    (peer : s.external.task? id = some other) : id = pid1 := by
  obtain ⟨_,f⟩ := mi.procs
  have tracked := (f.domain.task tid (Std.TreeMap.mem_iff_isSome_getElem?.mpr
    (Option.isSome_of_eq_some found))).resolve_left child
  rcases f.domain.task id (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some peer))
    with parent | same
  · exact parent
  · exact (different (Option.some.inj (same.trans tracked.symm))).elim

/-- G2 joint. The joint inline packet retires the engine, publishes its exit, queues no child
notification and keeps the sink bytes. The release is silent: PID 1 holds the sink reader, and
the engine's private, socket-free table has no descriptor on it (descriptor 0 is the input pipe). -/
theorem jointInlineResult {h j w i q} {run : ChildRun} {joint b req weights loaded past s t saved finish events}
    (input : ExitGroupEngineInput) (inv : Invariant installed h j w) (src : SourceFacts h j)
    (rec : Recorded h i q run joint) (cur : Current h i q run.tid)
    (launch : runqLaunch gateElf b req weights run loaded)
    (number : (Engine.syscallNumber saved.context).toNat = Llama2c.SYS_exit_group)
    (image : childExecutable j run.tid = some 4) (σ : GroupSite run loaded j s past t saved)
    (step : Engine.step P j (.reply [.value run.tid.val]) = .next finish events) :
    events = [.exit run.tid.toProcessId (inlineStatus saved)] ∧ finish.external.task? run.tid = none ∧
      finish.external.notifyingChild = none ∧
      Llama2c.pipeBytes finish run.sink = Llama2c.pipeBytes j run.sink := by
  have mi := src.machine
  have stop := src.extra.stop
  obtain ⟨child,facts⟩ := mi.procs
  have engine : EngineAt j run.tid := ⟨σ.off,image⟩
  -- PID 1's reader of the sink
  obtain ⟨file,at4,sinkPipe,fstatus⟩ := sinkReaderAtCurrent inv src rec cur σ.found
  simp only [descriptorFile?,Option.bind_eq_bind,Option.bind_eq_some_iff] at at4
  obtain ⟨_,_,_,_,entry4,_,opened⟩ := at4
  -- the engine's table, whose descriptor 0 is the input pipe
  obtain ⟨f0,zero,input0⟩ := input inv src rec cur σ.current σ.found σ.phase number image
  have zero' := zero
  simp only [descriptorFile?,Option.bind_eq_bind,σ.found,Option.bind_some,Option.bind_eq_some_iff] at zero'
  obtain ⟨table,tab,_⟩ := zero'
  have apart : run.source ≠ run.sink := sourceApart launch rec.started
  have separate : ∀ p ∈ table.descriptors.toList, p.2.openFileId ≠ entry4.openFileId := by
    rintro ⟨fd,entry⟩ member same
    have slot := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp member
    change entry.openFileId = entry4.openFileId at same
    have desc : descriptorFile? j run.tid fd = some file := by
      simpa only [descriptorFile?,Option.bind_eq_bind,σ.found,Option.bind_some,tab,
        show table.descriptors.get? fd = some entry from slot,same] using opened
    rcases mi.childFds.engine run.tid fd file engine.1 engine.2 desc with stdio | ⟨_,regular,_⟩
    · rcases stdio with ⟨rfl,_,_⟩ | ⟨_,write,_⟩
      · exact apart (OpenTarget.pipe.inj (input0.symm.trans
          ((congrArg OpenFile.target (Option.some.inj (zero.symm.trans desc))).trans sinkPipe)))
      · rw [fstatus] at write; contradiction
    · rcases regular with reg | reg <;> rw [sinkPipe] at reg <;> contradiction
  have plain : ∀ p ∈ table.descriptors.toList, ∀ o, j.external.openFiles.openFiles.get? p.2.openFileId = some o →
      ∀ sid, o.target ≠ .socket sid := by
    rintro ⟨fd,entry⟩ member other atFile sid
    have slot : table.descriptors.get? fd = some entry := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp member
    change j.external.openFiles.openFiles.get? entry.openFileId = some other at atFile
    have desc : descriptorFile? j run.tid fd = some other := by
      simpa only [descriptorFile?,Option.bind_eq_bind,σ.found,Option.bind_some,tab,slot] using atFile
    exact (mi.childFds.engine run.tid fd other engine.1 engine.2 desc).not_socket sid
  obtain ⟨root,init,_,live,_⟩ := mi.pid1.pid1Process.task
  have peer : ∃ id r, id ≠ run.tid ∧ j.external.task? id = some r ∧ r.holdsResources = true :=
    ⟨pid1,root,Ne.symm σ.off,init,by simp [Task.holdsResources,live]⟩
  have privateTable (id : Tid) (r : Task) (ne : id ≠ run.tid) (row : j.external.task? id = some r)
      (_ : r.holdsResources = true) : r.fileTable ≠ t.fileTable := by
    intro eq
    cases initPeer mi σ.off σ.found ne row
    exact (mi.childFds.own run.tid t r σ.off σ.found row) eq.symm
  have tables : Extra.KernelStop.ReleaseTables j.external :=
    ⟨stop.files,stop.ownership.1,stop.ownership.2,mi.sockets,mi.pid1.noKvm⟩
  obtain ⟨ev,gone,clear,pipes⟩ := ExitGroupInline.jointInline σ.joint σ.off (.of_machine mi facts) tables
    (stop.exitWork _ _ σ.found).1 σ.phase σ.quiet σ.filters σ.number σ.positive
    (fun _ _ ne row => KernelStop.separate_spaces inv mi ne row σ.found) tab opened sinkPipe separate plain
    peer privateTable step
  refine ⟨?_,gone,clear,?_⟩
  · rw [ev,σ.clean]
    rfl
  · simp only [Llama2c.pipeBytes]
    rw [pipes]

/-- G2 solo. The standalone inline packet publishes the same exit and keeps the sink bytes. -/
theorem soloInlineResult {run loaded j s past t saved v ev}
    (safe : Llama2c.PrefixConfined engineElf) {b req weights} (launch : runqLaunch gateElf b req weights run loaded)
    (σ : GroupSite run loaded j s past t saved)
    (step : Engine.step P s (.reply [.value run.tid.val]) = .next v ev) :
    ev = [.exit run.tid.toProcessId (inlineStatus saved)] ∧
      Llama2c.pipeBytes v soloPorts.sink = Llama2c.pipeBytes s soloPorts.sink := by
  have psafe := safe _ _ _ _ _ _ _ _ launch.2.1
  have robust : σ.st.robustHead = 0 :=
    ((soloRobustAtPrefixOf launch safe σ.hist σ.live).rows _ _ σ.solo.found).1
  have files := soloTerminalFiles psafe σ.hist σ.live σ.solo.found
  obtain ⟨evEq,pipes⟩ := ExitGroupInline.soloInline σ.solo σ.sphase σ.sfilters σ.number σ.positive σ.one
    σ.sordinary robust files step
  refine ⟨?_,?_⟩
  · rw [evEq,σ.sclean,σ.sleader]
    rfl
  · simp only [Llama2c.pipeBytes,KernelData.pipe?]
    rw [pipes]

/-- G2. The walk across the inline packet. Both kernels publish the same exit; the logs stay
equal and the joint engine is gone (`retiredSource`). -/
theorem exitGroupInline (input : ExitGroupEngineInput)
    (safe : Llama2c.PrefixConfined engineElf) : ExitGroupWalkAt fun tid answers => answers = [.value tid.val] := by
  intro h j w answers finish events i q run joint b req weights loaded past s t saved
    inv src rec cur launch pre source current found phase number image packet step
  subst packet
  obtain ⟨σ⟩ := groupSite safe inv src launch pre source current found phase number image
  obtain ⟨rfl,gone,quietAfter,jointSink⟩ := jointInlineResult input inv src rec cur launch number image σ step
  obtain ⟨call,_,_,_⟩ := pendingSyscall?_of current found phase
  obtain ⟨v,ev,soloStep⟩ := source.reply call _ finish _ step
  obtain ⟨rfl,soloSink⟩ := soloInlineResult safe launch σ soloStep
  let e : Edge := ⟨j,.reply [.value run.tid.val],finish,[.exit run.tid.toProcessId (inlineStatus saved)]⟩
  have output : Llama2c.pipeBytes finish run.sink = Llama2c.pipeBytes v soloPorts.sink :=
    jointSink.trans (σ.sink.trans soloSink.symm)
  have same : SameChildStep run.tid run.sink soloPorts.sink e ⟨s,e.decision,v,e.events⟩ := by
    refine ⟨rfl,?_,rfl,σ.sink,output,?_⟩
    · change (_ || (_ && _)) = true
      simp [σ.solo.current]
    · exact syscallEntry found phase σ.solo.found σ.sphase
  have m := EdgeMatch.paired (seen := past.flatMap Edge.events) soloStep same
  have clear : NoChildNotification e := ⟨σ.noNotify,quietAfter⟩
  have p := pre.advance σ.live clear (by simp [e,ChildSink.selected,current]) step m output
    (.equal (by simp [e]))
  refine ⟨_,_,⟨p.history,p.sink,p.ledger,p.ends⟩,retiredSource gone ?_⟩
  have old := pre.ledger.toExitLedger.live σ.live
  simp [List.flatMap_append,old,e]

/-- G3 packet. The joint machine accepts only the two packets (`acceptedJointPacket`). -/
theorem exitGroupPacketAt {h j w answers finish events run b req weights loaded t saved}
    (inv : Invariant installed h j w) (src : SourceFacts h j)
    (launch : runqLaunch gateElf b req weights run loaded)
    (current : j.external.current = some run.tid) (found : j.external.task? run.tid = some t)
    (phase : t.phase = .syscall saved)
    (number : (Engine.syscallNumber saved.context).toNat = Llama2c.SYS_exit_group)
    (image : childExecutable j run.tid = some 4)
    (step : Engine.step P j (.reply answers) = .next finish events) :
    answers = [.yield] ∨ answers = [.value run.tid.val] := by
  have mi := src.machine
  have stop := src.extra.stop
  have lo := launch.2.1.child.1
  have off : run.tid ≠ pid1 := fun eq => (Nat.ne_of_gt lo) (congrArg Tid.val eq)
  obtain ⟨quiet,_⟩ := callerAlive inv src off found phase image
  obtain ⟨child,facts⟩ := mi.procs
  obtain ⟨p,group⟩ := Procs.row_process facts.tasks found
  have leader : t.process = run.tid.toProcessId := facts.leaders _ _ found
  have ordinary : t.process ≠ .namespaceInit :=
    fun eq => (Nat.ne_of_gt lo) (congrArg ProcessId.val (leader.symm.trans eq))
  let jc : ExitGroupPacket.ExitCaller j.external run.tid t :=
    ⟨p,current,found,group,Procs.ExitGroupCall.members facts.leaders found,
      by simp [ProcessId.requireNotGlobalInit,ordinary]⟩
  obtain ⟨r,ran,_⟩ := ExitGroupInline.groupReplyRuns current found phase (mi.seccomp _ _ found)
    (BitVec.eq_of_toNat_eq number) step
  exact ExitGroupPacket.acceptedJointPacket jc off (.of_machine mi facts)
    ⟨stop.files,stop.ownership.1,stop.ownership.2,mi.sockets,mi.pid1.noKvm⟩ (stop.exitWork _ _ found).1
    phase quiet (by omega) (fun _ _ ne row => KernelStop.separate_spaces inv mi ne row found) ran

/-- G3. The walk of the current record across an engine `exit_group` reply. -/
theorem exitGroupWalk (input : ExitGroupEngineInput)
    (safe : Llama2c.PrefixConfined engineElf) : ExitGroupWalkSrc := by
  intro h j w answers finish events i q run joint b req weights loaded past s t saved
    inv src rec cur launch pre source current found phase number image step
  rcases exitGroupPacketAt inv src launch current found phase number image step with yield | inline
  · exact exitGroupYield safe inv src rec cur launch pre source current found phase number image
      yield step
  · exact exitGroupInline input safe inv src rec cur launch pre source current found phase number
      image inline step

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
