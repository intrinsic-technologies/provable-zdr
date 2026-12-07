import ProvableZdr.Spec.Gate.Observation
import ProvableZdr.Spec.Gate.LoaderDeath
import ProvableZdr.Spec.Gate.ChildKernel

namespace ProvableZdr.Spec.Gate
open LinuxUser LinuxUserPrelude

/-- Fork lifetimes begin with an authenticated request. A failed attempt consumes its index. -/
def attemptEdges (tr : Trace) (q : Attempt) :=
  ((tr.edges.take ((q.finishAt.getD tr.edges.length) + 1)).drop (q.beginAt + 1))

def executed (e : Edge) (tid : Tid) : Bool := Id.run do
  let .reply answers := e.decision | return false
  if e.before.external.current != some tid then return false
  let some task := e.before.external.task? tid | return false
  if task.phase == .exec then return (e.after.external.task? tid).any (·.phase.isUser)
  let some pending := e.before.external.pendingSyscall? tid | return false
  let ctx := pending.entry.context
  if Engine.syscallNumber ctx != 59 then return false
  let .ok result := Syscalls.execute e.before.external 59 (Engine.syscallArguments ctx) answers
      (Engine.cpuInfo P) | return false
  return match result.outcome with | .executes .. => true | _ => false

def engines (model : Model) (tr : Trace) : List (Nat × Tid × KernelState) :=
  (monitor model tr).attempts.toList.zipIdx.filterMap fun (q,i) => do
    let tid ← q.child
    let e ← (attemptEdges tr q).find? (executed · tid)
    return (i, tid, e.after)

private def exits (tid : Tid) (e : Edge) := e.events.filterMap fun
  | .exit p s => if p == tid.toProcessId then some s else none
  | _ => none

/-- For a completed reply, N requires the observed pre-fork failure, or the read of
the status byte after reaping this child. No exec of this lifetime may have succeeded. -/
def NoEngineFor (tr : Trace) (q : Attempt) : Prop :=
  q.releaseSleep = true ∧
  ((q.parentFailed = true ∧ q.child = none) ∨
    ∃ tid byte, q.child = some tid ∧ q.marker = some (octets [byte]) ∧ q.waited.isSome = true ∧
      q.drained = true ∧ (∀ e ∈ attemptEdges tr q, executed e tid = false) ∧
      (attemptEdges tr q).any (fun e => !(exits tid e).isEmpty) = true)

/-- Death in the kernel loader is a distinct source of an empty S frame. It needs a
positive observation on this child's exec path and excludes every runq instruction. -/
def loaderDeathObserved (tr : Trace) (q : Attempt) : Bool := Id.run do
  let some tid := q.child | return false
  let some status := q.waited | return false
  let edges := attemptEdges tr q
  return q.releaseSleep && q.drained && q.output.isEmpty && q.marker == some .empty &&
    status.toNat % 128 == Signal.SIGSEGV &&
    edges.any (fun e => e.call.any fun c => c.tid == tid && c.nr == 59 &&
      memory e.before tid c.args.arg1.toNat 8 == some ("/engine".toUTF8.push 0)) &&
    edges.any (fun e => e.events.any (loaderDeathEvent · tid)) &&
    (edges.flatMap (exits tid)).any (fun st => match st with
      | .killed sig _ => sig == Signal.SIGSEGV
      | _ => false) &&
    edges.all (fun e => match e.decision with
      | .run _ => e.actor != some tid || (e.before.external.currentSpace?.bind (·.executable)) != some 4
      | _ => true)

abbrev LoaderDeathFor (tr : Trace) (q : Attempt) : Prop := loaderDeathObserved tr q = true

/-- Keep input writers in the joint state visible to the projected pipe. A projected
EOF then requires the last writer to have been closed in the joint execution. -/
def projectKernel (child : ChildKernel.Child) (k : KernelData)
    (reader : OpenFileId) (source sink : PipeId) : KernelData :=
  let solo := child.kernel k pid1.toProcessId reader source sink
  {solo with openFiles.openFiles := k.openFiles.openFiles.filter (fun id f =>
    child.keepFile reader id || (f.target == .pipe source && decide f.Writable))}

/-- The concrete child projection from `ChildKernel.Child.kernel` (copied from lean-x86-proofs
Process/EngineProjection.Child.kernel).
Retain the actual TID, CPU, VM, backing, fd entries, namespaces, allocation cursors and queues.
Resource-table key normalization and the external-parent record follow the upstream construction. -/
def projectStart (s : KernelState) (tid : Tid) (source sink : PipeId) : Option KernelState := do
  let k := s.external
  guard (k.current == some tid)
  let task ← k.task? tid
  let proc ← k.process? task.process
  let space ← k.space? task.space
  let files ← k.fileTable? task.fileTable
  let fs ← k.fsContext? task.fsContext
  let (reader, _) ← k.openFiles.openFiles.toList.find? (fun (_, f) => f.target == .pipe sink && decide f.Readable)
  let child : ChildKernel.Child := ⟨tid, task, proc, space, files, fs⟩
  return {s with external := projectKernel child k reader source sink}

private def childEdge (tid : Tid) (e : Edge) : Bool :=
  match e.decision with
  | .run _ => e.before.external.current == some tid
  | .reply _ => e.before.external.current == some tid ||
    (e.before.external.current.isNone && e.before.external.notifyingChild == some tid.toProcessId)
  | .schedule t | .resume t _ => t == tid
  | _ => false

private def killCall (tid : Tid) (e : Edge) : Bool :=
  e.call.any fun c => c.tid == pid1 && c.nr == 62 && c.result == some 0 &&
    c.args.arg1 == BitVec.ofNat 64 tid.val && c.args.arg2 == BitVec.ofNat 64 Signal.SIGKILL

/-- Linux records an immediately delivered fatal signal on the process, or begins the
thread's fatal exit when it later takes a pending signal. Both are visible on Engine.step. -/
private def dyingOfKill (tid : Tid) (s : KernelState) : Bool :=
  let killed := fun st => match st with | ExitStatus.killed sig _ => sig == Signal.SIGKILL | _ => false
  (s.external.process? tid.toProcessId).any (fun p => p.groupExit.any killed || p.exitStatus.any killed) ||
    (s.external.task? tid).any (fun t => t.exitWork.any (fun w => killed w.status))

private def stillAlive (tid : Tid) (s : KernelState) : Bool :=
  (s.external.task? tid).any (fun t => t.exitWork.isNone) &&
  (s.external.process? tid.toProcessId).any (fun p => p.groupExit.isNone && p.exitStatus.isNone && p.leaderExitStatus.isNone)

private def deliveredKill (tid : Tid) (e : Edge) : Bool :=
  stillAlive tid e.before && (dyingOfKill tid e.after || (exits tid e).any fun
    | .killed sig _ => sig == Signal.SIGKILL
    | _ => false)

/-- Split at the actual delivery edge after PID 1 signals this child. A kill of a
zombie or an already exiting task cannot supply the split, even if it returns zero. -/
def deadlinePrefix (tid : Tid) (edges : List Edge) : Option (List Edge) := do
  let before := edges.takeWhile fun e => !killCall tid e
  let rest := edges.drop before.length
  let send ← rest.head?
  guard (stillAlive tid send.before)
  let untilDelivery := rest.takeWhile fun e => !deliveredKill tid e
  let _ ← rest[untilDelivery.length]?
  guard (untilDelivery.all fun e => stillAlive tid e.after)
  return before ++ untilDelivery

def DeadlineKilled (tr : Trace) (q : Attempt) (tid : Tid) : Prop :=
  q.child = some tid ∧ q.killSleep = true ∧ q.cleanupKilled = false ∧ q.kill = some 0 ∧
  (deadlinePrefix tid (attemptEdges tr q)).isSome = true ∧
  (∃ status, q.waited = some status ∧ status.toNat % 128 = Signal.SIGKILL) ∧
  ∃ core, .killed Signal.SIGKILL core ∈ (attemptEdges tr q).flatMap (exits tid)

structure ChildRun where
  tid : Tid
  source : PipeId
  sink : PipeId
  /-- Absent when the gate’s SIGKILL interrupted setup before a successful exec. -/
  jointStart : Option KernelState
  steps : List Edge

def childProjection (tr : Trace) (q : Attempt) : Option ChildRun := do
  let tid ← q.child
  let source ← q.pipes[0]?
  let sink ← q.pipes[1]?
  let es := attemptEdges tr q
  let cut := deadlinePrefix tid es
  let prefixEdges := cut.getD es
  match prefixEdges.dropWhile (fun e => !executed e tid) with
  | [] => guard cut.isSome; return ⟨tid, source, sink, none, []⟩
  | exec :: tail => return ⟨tid, source, sink, some exec.after, tail.filter (childEdge tid)⟩

/-- Identical initial registers, accessible virtual addresses, image bytes, creds and rlimits;
resource IDs and kernel allocation cursors may differ between a standalone loader and the joint exec. -/
def LaunchView (real loaded : KernelState) (tid : Tid) : Prop :=
  Machine.ThreadContext.capture real = Machine.ThreadContext.capture loaded ∧
  ∃ t u a b proc solo,
    real.external.task? tid = some t ∧ loaded.external.task? tid = some u ∧
    t.credentials = u.credentials ∧ real.external.process? t.process = some proc ∧
    loaded.external.process? u.process = some solo ∧ proc.limits = solo.limits ∧
    real.external.space? t.space = some a ∧ loaded.external.space? u.space = some b ∧
    a.executable = b.executable ∧ a.programBreak = b.programBreak ∧ a.regions = b.regions ∧
    ∀ access addr, a.readByte? real.external.backing access addr = b.readByte? loaded.external.backing access addr

def soloPorts : Llama2c.Ports := ⟨0,1,7,5⟩

def runqLaunch (gate : Prelude.Bytes.Chunked) (b : BootInput) (req weights : ByteArray)
    (run : ChildRun) (loaded : KernelState) : Prop :=
  let body := weights.toList.drop Llama2c.hdrLen
  let sys := (promptField req 0).toList
  let user := (promptField req 512).toList
  let root := withWeights (bootRoot gate b.minor) body
  weights.toList = Llama2c.ckptBytes body ∧
    Llama2c.LaunchFor engineElf loaded run.tid (Llama2c.deployment b.limits root sys user b.nrOpen)
      b.limits body sys user soloPorts ∧
    match run.jointStart with
    | none => run.steps = []
    | some joint => ∃ start, projectStart joint run.tid run.source run.sink = some start ∧
      LaunchView start loaded run.tid ∧ Llama2c.Files start run.tid body 7 5 ∧
      (∃ task fds r w, start.external.task? run.tid = some task ∧
        start.external.fileTable? task.fileTable = some fds ∧
        fds.descriptors.toList = [(0,⟨r,false⟩),(1,⟨w,false⟩),(2,⟨w,false⟩)] ∧
        min Llama2c.nofileLimit fds.minCapacity = Llama2c.nofileLimit) ∧
      descriptorFile? start run.tid 0 = some (Llama2c.pipeFile run.source 0) ∧
      descriptorFile? start run.tid 1 = some (Llama2c.pipeFile run.sink 1) ∧
      joint.external.pipeHasWriter run.source = false ∧ start.external.pipeHasWriter run.source = false ∧
      start.external.pipeHasReader run.sink = true ∧
      Llama2c.pipeBytes start run.source = Llama2c.stdin sys user ∧ Llama2c.pipeBytes start run.sink = []

/-- The decisions in this list execute from the standalone PrefixConfined launch, with exactly
these intermediate states and events. A rejection, gap or invariant break has no edge. -/
def AdmittedEdges : KernelState → List Edge → KernelState → Prop
  | s, [], final => s = final
  | s, e::es, final => e.before = s ∧ Engine.step P s e.decision = .next e.after e.events ∧
    AdmittedEdges e.after es final

private def phaseOf (e : Edge) (tid : Tid) := (e.before.external.task? tid).map (·.phase)

/-- Replies consult saved task state. A blocked wait can refer to different open-file IDs
in the two kernels. The syscall entry, accepted answers and transferred bytes still agree. -/
def KernelEntry (tid : Tid) (joint solo : Edge) : Prop :=
  match phaseOf joint tid, phaseOf solo tid with
  | some (.syscall x), some (.syscall y) | some (.blocked x _), some (.blocked y _) => x = y
  | some (.exiting x), some (.exiting y) => x = y
  | some (.trapped x), some (.trapped y) => x = y
  | _, _ => joint.before.external.current = none ∧ solo.before.external.current = none ∧
     joint.before.external.notifyingChild = some tid.toProcessId ∧
     solo.before.external.notifyingChild = some tid.toProcessId

private def withoutChildExit (tid : Tid) (events : List Event) := events.filter fun
  | .exit pid _ => pid != tid.toProcessId
  | _ => true

def SameChildStep (tid : Tid) (jointSink soloSink : PipeId) (j s : Edge) : Prop :=
  j.decision = s.decision ∧ childEdge tid s = true ∧
  withoutChildExit tid j.events = withoutChildExit tid s.events ∧
  Llama2c.pipeBytes j.before jointSink = Llama2c.pipeBytes s.before soloSink ∧
  Llama2c.pipeBytes j.after jointSink = Llama2c.pipeBytes s.after soloSink ∧
  match j.decision with
  | .run _ => phaseOf j tid = some .user ∧ phaseOf s tid = some .user ∧
    Machine.ThreadContext.capture j.before = Machine.ThreadContext.capture s.before
  | .reply _ | .resume _ _ => KernelEntry tid j s
  | .schedule who => who = tid
  | _ => False

private def SilentSchedule (tid : Tid) (sink : PipeId) (e : Edge) : Prop :=
  e.decision = .schedule tid ∧ e.events = [] ∧
    Llama2c.pipeBytes e.before sink = Llama2c.pipeBytes e.after sink

private def exitBookkeeping (tid : Tid) (e : Edge) : Option ExitStatus := do
  let .reply _ := e.decision | none
  if e.before.external.current == some tid then
    return (← (← e.before.external.task? tid).exitWork).status
  guard (e.before.external.current.isNone && e.before.external.notifyingChild == some tid.toProcessId)
  let p ← e.before.external.process? tid.toProcessId
  p.exitStatus <|> p.groupExit <|> p.leaderExitStatus

/-- One side can take exit stages after the other has actually emitted the same child's
exit with the same status. Only exit bookkeeping can stutter this way. -/
private def ExitStutter (tid : Tid) (sink : PipeId) (otherSeen : List Event) (e : Edge) : Prop :=
  ∃ status, exitBookkeeping tid e = some status ∧ .exit tid.toProcessId status ∈ otherSeen ∧
    (∀ ev ∈ e.events, ev = .exit tid.toProcessId status) ∧
    Llama2c.pipeBytes e.before sink = Llama2c.pipeBytes e.after sink

/-- Match child decisions in order. Silent child schedules can differ. A fatal trap can
finish a sole child inline while the joint kernel schedules the same child's exit stages. -/
inductive ReplayAlignment (tid : Tid) (jointSink soloSink : PipeId) :
    List Event → List Event → List Edge → List Edge → Prop where
  | done js ss : ReplayAlignment tid jointSink soloSink js ss [] []
  | paired {js ss j s jj sz} : SameChildStep tid jointSink soloSink j s →
      ReplayAlignment tid jointSink soloSink (js ++ j.events) (ss ++ s.events) jj sz →
      ReplayAlignment tid jointSink soloSink js ss (j :: jj) (s :: sz)
  | jointSchedule {js ss j jj sz} : SilentSchedule tid jointSink j →
      ReplayAlignment tid jointSink soloSink js ss jj sz →
      ReplayAlignment tid jointSink soloSink js ss (j :: jj) sz
  | soloSchedule {js ss s jj sz} : SilentSchedule tid soloSink s →
      ReplayAlignment tid jointSink soloSink js ss jj sz →
      ReplayAlignment tid jointSink soloSink js ss jj (s :: sz)
  | jointExit {js ss j jj sz} : ExitStutter tid jointSink ss j →
      ReplayAlignment tid jointSink soloSink (js ++ j.events) ss jj sz →
      ReplayAlignment tid jointSink soloSink js ss (j :: jj) sz
  | soloExit {js ss s jj sz} : ExitStutter tid soloSink js s →
      ReplayAlignment tid jointSink soloSink js (ss ++ s.events) jj sz →
      ReplayAlignment tid jointSink soloSink js ss jj (s :: sz)

/-- Every observed event agrees in order and content. An unfinished joint prefix can
owe the solo execution its single final exit if that same status is already committed. -/
def replayEvents (tid : Tid) (unfinished : Bool) (joint solo : List Edge) : Bool := Id.run do
  let j := joint.flatMap Edge.events
  let s := solo.flatMap Edge.events
  if j == s then return true
  let some last := joint.getLast? | return false
  let some (.exit pid status) := s.getLast? | return false
  if !unfinished || pid != tid.toProcessId || s.dropLast != j || j.contains (.exit pid status) then return false
  return ((last.after.external.task? tid).bind (fun t => t.exitWork.map (·.status))) == some status ||
    (last.after.external.process? pid).any (fun p =>
      p.groupExit == some status || p.exitStatus == some status || p.leaderExitStatus == some status)

def Replay (tid : Tid) (jointSink soloSink : PipeId) (loaded : KernelState)
    (joint : List Edge) (final : KernelState) (unfinished : Bool) : Prop :=
  ∃ solo, AdmittedEdges loaded solo final ∧
    ReplayAlignment tid jointSink soloSink [] [] joint solo ∧ replayEvents tid unfinished joint solo = true

def IsRunOf (tr : Trace) (q : Attempt) (run : ChildRun) (s : KernelState) (ending : Ending) (out : ByteArray) : Prop :=
  q.inputClosed = true ∧ q.releaseSleep = true ∧ q.killSleep = true ∧ q.drained = true ∧ q.marker = some .empty ∧
  ∃ status kill final, q.waited = some status ∧ q.kill = some kill ∧
    ending = observedEnding status none ∧ Replay run.tid run.sink soloPorts.sink s run.steps final (ending == .signaled 9) ∧
    out = q.output ∧ out = (if run.jointStart.isNone then .empty else octets (Llama2c.pipeBytes final soloPorts.sink)) ∧
    match ending with
    | .signaled 9 => DeadlineKilled tr q run.tid
    | .exited code => run.jointStart.isSome = true ∧
      .exited code.toNat ∈ run.steps.flatMap (exits run.tid)
    | .signaled sig => sig = Signal.SIGSEGV ∧ run.jointStart.isSome = true ∧
      ∃ core, .killed sig core ∈ run.steps.flatMap (exits run.tid)
    | .notStarted => False

end ProvableZdr.Spec.Gate
