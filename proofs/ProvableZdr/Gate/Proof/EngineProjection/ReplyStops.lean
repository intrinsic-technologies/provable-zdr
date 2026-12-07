import ProvableZdr.Gate.Proof.EngineProjection.RunHistory
import ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedFd.ReadMarker
import ProvableZdr.Gate.Proof.Machine.HistoryInduction

namespace ProvableZdr.Gate.Proof.EngineProjectionCases
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.EngineProjection
open LinuxUser.Syscalls.Files Extra Extra.EngineReplay

/-- Stopping engine replies can only need a syscall handler outside the modeled startup
controls. Every stage of a child exit already has a quiet stop and a direct completion. -/
theorem replyStopsAt {h s w answers} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (stops : ∀ {tid} (call : KernelData.PendingSyscall s.external tid) stop,
      s.external.pendingSyscall? tid = some call → ¬KernelStop.StartupControl call.entry →
      ¬replySafe.PagingStop s answers stop →
      Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
        (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .error stop →
      Boot.QuietStop stop)
    (completes : ∀ {tid} (call : KernelData.PendingSyscall s.external tid) r,
      s.external.pendingSyscall? tid = some call →
      ¬(KernelStop.StartupControl call.entry ∧ call.task.signalPending = false) →
      Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
        (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r →
      Files.DeliveryReady r.kernel → (∀ ctx fp, r.outcome ≠ .restores ctx fp) →
      ¬replySafe.Direct tid r → ¬replySafe.QuietExec s tid r →
      Quiet.SafeResult (Engine.completeSyscall P s tid r)) :
    Quiet.SafeResult (Engine.step P s (.reply answers)) := by
  apply reply_of_source answers inv src
  · intro tid selected stop _ handler off
    rcases handler with ⟨call,pending,_,raw⟩ | ⟨task,work,child,found,phase,raw⟩
    · by_cases startup : KernelStop.StartupControl call.entry
      · exact KernelStop.startup_reply_stop call src.machine.pid1.noKvm startup raw
      · exact stops call stop pending startup off raw
    · cases stage : work.stage with
      | cleanup => exact KernelStop.exit_cleanup_stop inv src.extra.stop src.machine selected found phase stage raw
      | release => exact KernelStop.exit_release_stop src.extra.stop src.machine selected found stage raw
      | notify => exact KernelStop.exit_notify_stop src.machine child selected found stage raw
  · intro tid selected r _ handler ready nonrestore indirect nonexec
    rcases handler with ⟨call,pending,_,raw⟩ | ⟨task,work,_,found,phase,raw⟩
    · by_cases startup : KernelStop.StartupControl call.entry ∧ call.task.signalPending = false
      · obtain ⟨_,found,_⟩ := pendingSyscall_lookup call
        obtain ⟨_,procs⟩ := src.machine.procs
        exact (indirect (KernelStop.startup_reply_direct call src.machine.pid1.noKvm
          startup.1 procs.tasks startup.2 (src.extra.prefixRest.noNotify _ _ found) raw)).elim
      · exact completes call r pending startup raw ready nonrestore indirect nonexec
    · exact (indirect (KernelStop.exit_reply_direct inv src.machine src.extra.stop selected found phase raw)).elim

/-- At the selected engine task, all three standard descriptors resolve to open pipe ends. -/
theorem querySite {h s tid t entry} (src : SourceFacts h s)
    (engine : EngineAt s tid) (selected : s.external.current = some tid)
    (row : s.external.task? tid = some t) (phase : t.phase = .syscall entry)
    (small : ((Engine.syscallArguments entry.context).arg1.setWidth 32).toNat ∈ [0,1,2]) :
    Nonempty (PipeQuerySite s.external (Engine.syscallArguments entry.context)) := by
  let n := ((Engine.syscallArguments entry.context).arg1.setWidth 32).toNat
  obtain ⟨f,atFd⟩ := src.extra.engineOccupied tid t engine.1 row
    (fun _ exits => by rw [phase] at exits; contradiction) engine.2 n small
  have kind := src.machine.childFds.engine tid n f engine.1 engine.2 atFd
  obtain ⟨p,pipe,flags⟩ : ∃ p, f.target = .pipe p ∧ (f.status = 0 ∨ f.status = 1) := by
    rcases kind with (⟨_,flags,p,pipe⟩ | ⟨_,flags,p,pipe⟩) | ⟨large,_⟩
    · exact ⟨p,pipe,Or.inl flags⟩
    · exact ⟨p,pipe,Or.inr flags⟩
    · change n ∈ [0,1,2] at small
      simp only [List.mem_cons,List.not_mem_nil,or_false] at small
      change 3 ≤ n at large
      rcases small with z | o | two <;> omega
  unfold descriptorFile? at atFd
  cases atTable : s.external.fileTable? t.fileTable with
  | none => simp [row,atTable] at atFd
  | some table =>
    cases atEntry : table.descriptors.get? n with
    | none => simp only [row,atTable,atEntry,Option.bind_eq_bind,Option.bind_some,Option.bind_none] at atFd; contradiction
    | some slot =>
      have opened : s.external.openFiles.openFiles.get? slot.openFileId = some f := by
        simpa only [row,atTable,atEntry,Option.bind_eq_bind,Option.bind_some] using atFd
      have currentTable : s.external.currentFileTable? = some table := by
        simp [KernelData.currentFileTable?,KernelData.currentTask?,selected,row,atTable]
      have path : f.hasFlag OpenFlags.O_PATH = false := by
        rcases flags with a | a <;> simp only [OpenFile.hasFlag,a] <;> decide
      exact ⟨⟨table,currentTable,⟨n,slot,f,atEntry,opened⟩,rfl,p,pipe,path⟩⟩

/-- These calls have neither stream output nor exit events. The device queries return
a deterministic errno on the standard pipes. -/
def PipeControl (entry : SyscallEntry) : Prop :=
  Engine.syscallNumber entry.context = 16 ∨
    (Engine.syscallNumber entry.context = 8 ∧ (Engine.syscallArguments entry.context).arg1 = 0)

def QuietControl (entry : SyscallEntry) : Prop :=
  KernelStop.StartupControl entry ∨ PipeControl entry

/-- Pipe queries reject surplus answers. With an empty packet they return their errno
without changing any kernel row. -/
theorem pipeControlDispatch {h s tid} (src : SourceFacts h s) (image : EngineAt s tid)
    (call : KernelData.PendingSyscall s.external tid) (kind : PipeControl call.entry) :
    ∃ q : StreamQuery (Engine.syscallArguments call.entry.context), ∀ answers,
      Syscalls.execute s.external (Engine.syscallNumber call.entry.context) (Engine.syscallArguments call.entry.context)
        answers (Engine.cpuInfo P) =
        if answers = [] then .ok ⟨.returns q.result,s.external,[]⟩ else .error (.input .extra) := by
  let args := Engine.syscallArguments call.entry.context
  obtain ⟨selected,found,phase⟩ := pendingSyscall_lookup call
  have query (q : StreamQuery args) (number : Engine.syscallNumber call.entry.context = q.number)
      (small : (args.arg1.setWidth 32).toNat ∈ [0,1,2]) :
      ∃ query : StreamQuery args, ∀ answers,
        Syscalls.execute s.external (Engine.syscallNumber call.entry.context) args answers (Engine.cpuInfo P) =
          if answers = [] then .ok ⟨.returns query.result,s.external,[]⟩ else .error (.input .extra) := by
    obtain ⟨site⟩ := querySite src image selected found phase small
    have task : s.external.currentTask?.isSome = true := by simp [KernelData.currentTask?,selected,found]
    exact ⟨q,fun answers => number ▸ pipe_query_execute q site src.machine.pid1.noKvm.allKvmReferenced task answers _⟩
  have valid := (src.machine.childCalls.engine.pending tid image.1 call image.2).1.args
  rcases kind with ioctl | ⟨seek,stdin⟩
  · rw [ioctl] at valid
    change (args.arg1 == 1 && args.arg2 == Llama2c.TIOCGWINSZ) = true at valid
    obtain ⟨fd,req⟩ := Bool.and_eq_true_iff.mp valid
    have request : (args.arg2.setWidth 32).setWidth 64 = Syscalls.Ioctl.TIOCGWINSZ := by
      rw [beq_iff_eq.mp req]; rfl
    exact query (.winsize request) ioctl (by simp [beq_iff_eq.mp fd])
  · rw [seek] at valid
    change ((args.arg1 == 3 && args.arg2 == 0 &&
      (args.arg3 == Llama2c.SEEK_CUR || args.arg3 == Llama2c.SEEK_END)) ||
      (args.arg1 == 0 && args.arg3 == Llama2c.SEEK_CUR)) = true at valid
    change args.arg1 = 0 at stdin
    have whence : args.arg3 = Llama2c.SEEK_CUR := by simpa [stdin] using valid
    have current : args.arg3.setWidth 32 = Syscalls.Files.Lseek.Arguments.SEEK_CUR := by rw [whence]; rfl
    exact query (.seek current) seek (by simp [stdin])

/-- A selected engine caller still belongs to the active incarnation. Its pending
entry precedes the parent's delivery cut. -/
theorem pendingSignalQuiet {h s w tid} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (image : EngineAt s tid) (call : KernelData.PendingSyscall s.external tid) : call.task.signalPending = false := by
  obtain ⟨_,found,phase⟩ := pendingSyscall_lookup call
  have live : call.task.exitWork = none := by simp [Task.exitWork,phase]
  obtain ⟨_,_,_,_,_,_,_,_,rfl,rec,cur,_,_⟩ := src.extra.replay.locateAwake image.1 found live image.2 (by simp [phase])
  exact currentEngineQuiet inv src rec cur found live image.2

/-- An engine reply can stop outside the environment only at a pending call outside the
startup handlers and standard pipe queries. This also covers every exit stage. -/
theorem replySafeOfControls {h s w answers} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (turn : engineTurn s (.reply answers) = true)
    (controls : ∀ {tid} (call : KernelData.PendingSyscall s.external tid),
      s.external.pendingSyscall? tid = some call → QuietControl call.entry) : Quiet.SafeResult (Engine.step P s (.reply answers)) := by
  apply replyStopsAt inv src
  · intro tid call stop pending outside _ raw
    have image : EngineAt s tid := by simpa [EngineAt,engineTurn,actor,call.selected] using turn
    rcases controls call pending with startup | pipe
    · exact (outside startup).elim
    · obtain ⟨q,dispatch⟩ := pipeControlDispatch src image call pipe
      rw [dispatch] at raw
      split at raw <;> cases raw
      exact .input _
  · intro tid call r pending outside raw _ _ indirect _
    have image : EngineAt s tid := by simpa [EngineAt,engineTurn,actor,call.selected] using turn
    have quiet := pendingSignalQuiet inv src image call
    rcases controls call pending with startup | pipe
    · exact (outside ⟨startup,quiet⟩).elim
    · obtain ⟨q,dispatch⟩ := pipeControlDispatch src image call pipe
      rw [dispatch] at raw
      split at raw <;> cases raw
      obtain ⟨_,found,_⟩ := pendingSyscall_lookup call
      apply False.elim (indirect ?_)
      exact ⟨by cases q <;> simp only [StreamQuery.result] <;> decide,call,pending,quiet,src.extra.prefixRest.noNotify _ _ found⟩

/-- A concrete broken reply or non-environment gap identifies a pending engine
syscall. Exits and quiet controls have already been checked at the source. -/
theorem stoppedReplyPending {h s w answers} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (turn : engineTurn s (.reply answers) = true) (stopped : ¬Quiet.SafeResult (Engine.step P s (.reply answers))) :
    ∃ tid, ∃ call : KernelData.PendingSyscall s.external tid, EngineAt s tid ∧
      s.external.pendingSyscall? tid = some call ∧ ¬QuietControl call.entry := by
  apply Classical.byContradiction
  intro absent
  apply stopped (replySafeOfControls inv src turn ?_)
  intro tid call pending
  apply Classical.byContradiction
  intro outside
  have image : EngineAt s tid := by simpa [EngineAt,engineTurn,actor,call.selected] using turn
  exact absent ⟨tid,call,image,pending,outside⟩

/-- A stopped packet can only occur at one of these saved kernel entries.
A remaining seek uses the regular checkpoint descriptor. -/
def StopCall (entry : SyscallEntry) : Prop :=
  (Engine.syscallNumber entry.context).toNat ∈ [0,1,2,3,8,9,10,11,12,19,20,231] ∧
    ((Engine.syscallNumber entry.context).toNat = 8 → (Engine.syscallArguments entry.context).arg1 = 3)

theorem remainingStopCall {h s tid} (src : SourceFacts h s) (image : EngineAt s tid)
    (call : KernelData.PendingSyscall s.external tid) (outside : ¬ QuietControl call.entry) : StopCall call.entry := by
  let n := (Engine.syscallNumber call.entry.context).toNat
  let args := Engine.syscallArguments call.entry.context
  have valid : Llama2c.argsOk n args = true :=
    (src.machine.childCalls.engine.pending tid image.1 call image.2).1.args
  have noArch : n ≠ 158 := by
    intro arch
    rw [arch] at valid
    change (args.arg1 == Llama2c.ARCH_SET_FS) = true at valid
    apply outside (.inl (.inr ⟨BitVec.eq_of_toNat_eq arch,?_⟩))
    change args.arg1.setWidth 32 = _
    rw [beq_iff_eq.mp valid]; rfl
  have noTid : n ≠ 218 := fun num => outside (.inl (.inl (BitVec.eq_of_toNat_eq num)))
  have noIoctl : n ≠ 16 := fun num => outside (.inr (.inl (BitVec.eq_of_toNat_eq num)))
  constructor
  · have allowed := allowed_of_args valid
    change n ∈ [0,1,2,3,8,9,10,11,12,16,19,20,158,218,231] at allowed
    change n ∈ _
    simpa only [List.mem_cons,List.not_mem_nil,or_false,noArch,noTid,noIoctl,false_or] using allowed
  · intro seek
    change n = 8 at seek
    rw [seek] at valid
    change ((args.arg1 == 3 && args.arg2 == 0 &&
      (args.arg3 == Llama2c.SEEK_CUR || args.arg3 == Llama2c.SEEK_END)) ||
      (args.arg1 == 0 && args.arg3 == Llama2c.SEEK_CUR)) = true at valid
    rcases Bool.or_eq_true_iff.mp valid with regular | stdin
    · exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp regular).1).1
    · exact (outside (.inr (.inr ⟨BitVec.eq_of_toNat_eq seek,beq_iff_eq.mp (Bool.and_eq_true_iff.mp stdin).1⟩))).elim

/-- At a stopped reply the two selected tasks have the same saved syscall entry.
The sole handler obligation compares this concrete packet on that matched prefix. -/
theorem stoppedReplyOfMatched {h s w answers result} (inv : Invariant installed h s w)
    (safe : Llama2c.PrefixConfined engineElf) (turn : engineTurn s (.reply answers) = true)
    (step : Engine.step P s (.reply answers) = result) (stopped : ¬Quiet.SafeResult result)
    (reflect : ∀ {i q run joint b req weights loaded past solo},
      Recorded h i q run joint → Current h i q run.tid → Origin h s b →
      runqLaunch gateElf b req weights run loaded → Llama2c.PrefixSafe loaded run.tid soloPorts →
      ProjectionPrefix run joint loaded run.steps past solo →
      (∀ e ∈ past, Ladder.exitStatus? e.events = none) → NextSource run past s solo →
      EngineAt s run.tid → ∀ (a : KernelData.PendingSyscall s.external run.tid)
        (z : KernelData.PendingSyscall solo.external run.tid),
      s.external.pendingSyscall? run.tid = some a → solo.external.pendingSyscall? run.tid = some z →
      z.entry = a.entry → StopCall a.entry → Engine.step P solo (.reply answers) = result) :
    StopReplay h s (.reply answers) result := by
  have src := inv.sourceFacts
  obtain ⟨tid,call,image,pending,kind⟩ := stoppedReplyPending inv src turn (step ▸ stopped)
  obtain ⟨selected,found,phase⟩ := pendingSyscall_lookup call
  have live : call.task.exitWork = none := by simp [Task.exitWork,phase]
  have alive := src.extra.replay.unkilled (t := call.task) image.1 found live image.2 (by simp [phase])
  apply stopAtMatched (d := .reply answers) (result := result) src.extra.replay inv.reached image.1 image.2 found live alive
    (by simp [Edge.actor,selected])
  intro i q run joint b req weights loaded past solo who rec cur origin launch pre noExit source
  subst tid
  have mode := source.context call.task found (.inr (.inr ⟨_,phase⟩))
  obtain ⟨stand,rel,_⟩ := ChildMode.syscall_rel (saved := call.entry) mode (by simp [found,phase])
  obtain ⟨task,row,ph⟩ := Option.map_eq_some_iff.mp stand
  obtain ⟨other,soloAt,_,eq⟩ := pendingSyscall?_of rel.ext.soloSelected row ph
  exact reflect rec cur origin launch (safe _ _ _ _ _ _ _ _ launch.2.1) pre noExit source image
    call other pending soloAt eq (remainingStopCall src image call kind)

end ProvableZdr.Gate.Proof.EngineProjectionCases
