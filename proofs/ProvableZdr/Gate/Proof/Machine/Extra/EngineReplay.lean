import ProvableZdr.Gate.TraceProofs.ChildWalk
import ProvableZdr.Gate.TraceProofs.OpenAgreeLaunch
import ProvableZdr.Gate.TraceProofs.ProjectionPrefix
import ProvableZdr.Gate.Contracts.Launch.ExecHistory
import ProvableZdr.Gate.Proof.Machine.EngineImageHistory
import ProvableZdr.Gate.Proof.EngineSafety
import ProvableZdr.Gate.Contracts.Attempt.Wait
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.FilePair

namespace ProvableZdr.Gate.Proof.Extra
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserPrelude
open LinuxUserProofs LinuxUserProofs.EngineProjection

namespace EngineReplay

/-- The boot of this history fixes the resource limits and descriptor ceiling of a replay. -/
def Origin (h : List Edge) (s : KernelState) (b : BootInput) : Prop :=
  BootOk installed gateElf b ∧
    sBoot installed gateElf b = some ((h.head?.map Edge.before).getD s)

/-- The monitor and the observer identify the same lifetime even when Linux reuses a TID. -/
structure Recorded (h : List Edge) (i : Nat) (q : Attempt) (run : ChildRun) (joint : KernelState) : Prop where
  attempt : (monAt installed h).attempts[i]? = some q
  projection : childProjection (history h) q = some run
  started : run.jointStart = some joint

/-- An archived prefix remains available after delivery, collection and output drain. Only the
current, uncut incarnation also needs to describe the next source on the joint machine. -/
def Current (h : List Edge) (i : Nat) (q : Attempt) (tid : Tid) : Prop :=
  (monAt installed h).active = some i ∧ outstandingChild h = some tid ∧
    deadlinePrefix tid (attemptEdges (history h) q) = none

/-- No fatal status has been committed or published for the child's thread group. PID 1's
accepted `kill` commits the group exit of a parked child before that child runs again. -/
def Unkilled (s : KernelState) (tid : Tid) : Prop :=
  (s.external.process? tid.toProcessId).any
    (fun p => p.groupExit.isNone && p.exitStatus.isNone && p.leaderExitStatus.isNone) = true

/-- The state read by the next child decision. The saved registers and page correspondence are
in the user, syscall and parked cases of `runSem`. A staged exit in both kernels retains the
actual work on both sides. An exit already paid by the standalone prefix instead retains the
joint release and retirement evidence for its next selected edge. -/
structure NextSource (run : ChildRun) (past : List Edge) (j s : KernelState) : Prop where
  live : ∀ t, j.external.task? run.tid = some t → t.exitWork = none →
    ∀ e ∈ past, Ladder.exitStatus? e.events = none
  context : ∀ t, j.external.task? run.tid = some t →
    (t.phase = .user ∨ (∃ ctx, t.phase = .parked ctx) ∨ (∃ entry, t.phase = .syscall entry)) →
    runSem run (engineSocketView j) s
  /-- An accepted packet at a pending engine call also enables the solo handler. The saved
  entries are paired by `context`; fatal delivery may change the joint successor. -/
  reply : KernelData.PendingSyscall j.external run.tid → ∀ ans u es,
    Engine.step P j (.reply ans) = .next u es →
    ∃ v events, Engine.step P s (.reply ans) = .next v events
  waits : ∀ t entry, j.external.task? run.tid = some t → ChildWaiting t.phase entry →
    ∃ other, s.external.task? run.tid = some other ∧ ChildWaiting other.phase entry
  trap : ∀ t cause, j.external.task? run.tid = some t → t.phase = .trapped cause →
    (s.external.task? run.tid).map Task.phase = some (.trapped cause)
  /-- The source pipe agrees while the engine runs and while it is parked: PID 1's turns keep the
  parked engine's pipes (`parkedView`), and a restore reads them again. -/
  input : ∀ t, j.external.task? run.tid = some t → (t.phase = .user ∨ ∃ ctx, t.phase = .parked ctx) →
    Llama2c.pipeBytes j run.source = Llama2c.pipeBytes s soloPorts.source
  exitWork : ∀ t work, j.external.task? run.tid = some t → t.phase = .exiting work →
    (s.external.task? run.tid).bind Task.exitWork = some work ∨
      .exit run.tid.toProcessId work.status ∈ past.flatMap Edge.events
  paid : ∀ last status, run.steps.getLast? = some last →
    past.flatMap Edge.events = run.steps.flatMap Edge.events ++ [.exit run.tid.toProcessId status] →
    PendingWork run.tid last.after status →
    ∀ e : Edge, e.before = j → ChildSink.selected run.tid e = true →
      Engine.step P e.before e.decision = .next e.after e.events → PendingExitStep run last e status
  /-- While the joint engine has no exit work, its stdout pipe has the standalone pipe's chunk
  layout and page cache, and each side still has a reader. Equal bytes alone leave a write free
  to fail or block on one side only. -/
  output : ∀ t, j.external.task? run.tid = some t → t.exitWork = none →
    ∃ p q, j.external.pipe? run.sink = some p ∧ s.external.pipe? soloPorts.sink = some q ∧
      p.buffers = q.buffers ∧ p.cachedPages = q.cachedPages ∧
      j.external.pipeHasReader run.sink = true ∧ s.external.pipeHasReader soloPorts.sink = true
  /-- While the joint engine has no exit work, its descriptors 0 to 4 name the standalone run's
  objects, the two descriptor tables have the same installed and reserved slots below the
  descriptor limit, and the input pipe has the standalone pipe's chunk layout. Equal bytes and
  equal open descriptions leave a short `read` and the descriptor chosen by `open` free to differ. -/
  files : ∀ t, j.external.task? run.tid = some t → t.exitWork = none → FilePair run j s

end EngineReplay

/-- Each observed exec has a matched prefix for every compatible standalone launch. A live
engine also has a concrete launch for its own boot and request, so a local consumer can
instantiate the universal without waiting for collection. Its window is uncut exactly while no
fatal status is recorded on its group: PID 1's accepted kill is the only source of such a status
on a task that has not begun exit, and that send is the cut. A killed engine that has not begun
exit is parked: PID 1 was selected at the send, and the child's next schedule starts its exit. -/
structure EngineReplay (h : List Edge) (s : KernelState) : Prop where
  locate : ∀ tid t, tid ≠ pid1 → s.external.task? tid = some t → t.exitWork = none →
    childExecutable s tid = some 4 →
    ∃ i q run joint b req weights loaded, run.tid = tid ∧
      EngineReplay.Recorded h i q run joint ∧ (monAt installed h).active = some i ∧
      outstandingChild h = some tid ∧
      (EngineReplay.Unkilled s tid ↔ deadlinePrefix tid (attemptEdges (history h) q) = none) ∧
      EngineReplay.Origin h s b ∧ runqLaunch gateElf b req weights run loaded
  parked : ∀ tid t, tid ≠ pid1 → s.external.task? tid = some t → t.exitWork = none →
    childExecutable s tid = some 4 → ¬ EngineReplay.Unkilled s tid → ∃ ctx, t.phase = .parked ctx
  walk : ∀ {i q run joint}, EngineReplay.Recorded h i q run joint →
    ∀ {b req weights loaded}, EngineReplay.Origin h s b → runqLaunch gateElf b req weights run loaded →
    ∃ past solo, ProjectionPrefix run joint loaded run.steps past solo ∧
      (EngineReplay.Current h i q run.tid → EngineReplay.NextSource run past s solo)

namespace EngineReplay

theorem boot {b s} (loaded : sBoot installed gateElf b = some s) : EngineReplay [] s := by
  refine ⟨?_,?_,?_⟩
  · intro tid t child found
    exact (child ((ProcessDomain.boot loaded).onlyTask tid t found)).elim
  · intro tid t child found
    exact (child ((ProcessDomain.boot loaded).onlyTask tid t found)).elim
  · intro i q run joint recorded
    have impossible : (#[] : Array Attempt)[i]? = some q := recorded.attempt
    simp at impossible

/-- A task that is not parked belongs to a group without a recorded fatal status. -/
theorem unkilled {h s tid t} (held : EngineReplay h s) (child : tid ≠ pid1)
    (found : s.external.task? tid = some t) (live : t.exitWork = none)
    (engine : childExecutable s tid = some 4) (awake : ∀ ctx, t.phase ≠ .parked ctx) : Unkilled s tid :=
  Classical.byContradiction fun dead =>
    let ⟨ctx,phase⟩ := held.parked tid t child found live engine dead
    awake ctx phase

/-- The locator of an engine whose group has no recorded fatal status: its window is current. -/
theorem locateCurrent {h s tid t} (held : EngineReplay h s) (child : tid ≠ pid1)
    (found : s.external.task? tid = some t) (live : t.exitWork = none)
    (engine : childExecutable s tid = some 4) (alive : Unkilled s tid) :
    ∃ i q run joint b req weights loaded, run.tid = tid ∧ Recorded h i q run joint ∧
      Current h i q tid ∧ Origin h s b ∧ runqLaunch gateElf b req weights run loaded := by
  obtain ⟨i,q,run,joint,b,req,weights,loaded,who,rec,active,out,uncut,origin,launch⟩ :=
    held.locate tid t child found live engine
  exact ⟨i,q,run,joint,b,req,weights,loaded,who,rec,⟨active,out,uncut.mp alive⟩,origin,launch⟩

/-- The locator of an engine in any phase other than parked. -/
theorem locateAwake {h s tid t} (held : EngineReplay h s) (child : tid ≠ pid1)
    (found : s.external.task? tid = some t) (live : t.exitWork = none)
    (engine : childExecutable s tid = some 4) (awake : ∀ ctx, t.phase ≠ .parked ctx) :
    ∃ i q run joint b req weights loaded, run.tid = tid ∧ Recorded h i q run joint ∧
      Current h i q tid ∧ Origin h s b ∧ runqLaunch gateElf b req weights run loaded :=
  held.locateCurrent child found live engine (held.unkilled child found live engine awake)

/-- The fatal-status test reads only the group's process row. -/
theorem unkilled_congr {a b : KernelState} {tid : Tid}
    (same : a.external.process? tid.toProcessId = b.external.process? tid.toProcessId) :
    Unkilled a tid ↔ Unkilled b tid := by
  unfold Unkilled
  rw [same]

/-- At the commit boundary neither machine has taken a child decision yet. The output is the
one on the exec successor, even if the eventual observer ends at a later peer turn. -/
theorem seed {b req weights run joint loaded} (launch : runqLaunch gateElf b req weights run loaded)
    (started : run.jointStart = some joint) :
    ProjectionPrefix run joint loaded [] [] loaded := .start (runqLaunch_initial_sink launch started)

/-- A started projection contains its exec edge, so the head of its trace identifies the
actual boot state even when the final joint state is supplied by a different proof. -/
theorem origin_of_trace {b initial ds q run joint} (s : KernelState)
    (ok : BootOk installed gateElf b) (boot : sBoot installed gateElf b = some initial)
    (projected : childProjection (trace initial ds) q = some run)
    (started : run.jointStart = some joint) : Origin (trace initial ds).edges s b := by
  obtain ⟨exec,atExec,_,_⟩ := exec_of_projection projected started
  refine ⟨ok, ?_⟩
  cases ds with
  | nil => simp [trace] at atExec
  | cons d ds =>
    cases step : Engine.step P initial d <;> simp [trace,step] at atExec ⊢
    exact boot

/-- A projection finishes on the last retained edge of its own attempt. Collection provides
the exit event needed for equality of completed logs. -/
theorem finish {h s i q run joint b req weights loaded} (held : EngineReplay h s)
    (recorded : Recorded h i q run joint) (origin : Origin h s b)
    (launch : runqLaunch gateElf b req weights run loaded) (unfinished : Bool)
    (published : unfinished = false → RanEngine run.tid run.steps →
      ∃ code, .exit run.tid.toProcessId code ∈ run.steps.flatMap Edge.events) :
    ∃ final, Replay run.tid run.sink soloPorts.sink loaded run.steps final unfinished ∧
      sinkAtEnd run.sink (Llama2c.pipeBytes joint run.sink) run.steps =
        Llama2c.pipeBytes final soloPorts.sink ∧
      (unfinished = false → ∃ ds, (Ladder.trace P loaded ds).events = run.steps.flatMap Edge.events) := by
  obtain ⟨_, final, p, _⟩ := held.walk recorded origin launch
  exact ⟨final, p.finish unfinished published⟩

end EngineReplay
end ProvableZdr.Gate.Proof.Extra
