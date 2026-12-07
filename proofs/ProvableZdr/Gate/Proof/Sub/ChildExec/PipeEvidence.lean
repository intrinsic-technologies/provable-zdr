import ProvableZdr.Gate.Proof.Machine.Extra.ChildExecPipeWalk
import ProvableZdr.Gate.Proof.Machine.Extra.ChildExecChannels
import ProvableZdr.Gate.Proof.Machine.EngineReadRequest
import ProvableZdr.Gate.Contracts.Launch.Inputs
import ProvableZdr.Gate.Contracts.Reply.SessionAuth
import ProvableZdr.Gate.Proof.Machine.HistoryInduction
import ProvableZdr.Gate.Proof.Machine.Extra.ChildExecProjection
import ProvableZdr.Gate.Proof.Machine.Extra.ChildExecRequest
import ProvableZdr.Gate.Proof.Launch.AttemptMonitorHistory
import ProvableZdr.Gate.Proof.Faithful.Facts
import ProvableZdr.Gate.Contracts.Reply.EdgeCut

/-!
# The exec's stdio pipes, in step form (`pipeEvidence`)

At the selected exec edge of the child forked at `fork`, the child's stdin and stdout are the
attempt's input and output pipes, the input pipe has no writer and holds the request's prompt
lines, and the output pipe has a reader and is empty (`exec_pipes_step`). It runs on one reached
edge (the seed) from the fork's fields; the trace leaf
`GateContract.exec_launch_state.pipeEvidence` is its corollary.

The fork and the setup walk come from the child track (`channels_at_exec`), matched with the given
fork by the outstanding-child continuity on both sides (`same_fork`); the four pipe facts hold at
the fork (`Birth`), are carried through setup by `prepared_walk`, and across the exec edge.

Open, as explicit hypotheses:
* `SetupFrames`: the reply and retry edges of the setup walk keep the four facts;
* `SetupResumes`: the child, outstanding along the setup tail, is resumable before each of its edges;
* `ExecPipeContents`: the exec edge keeps the reader and both queues when PID 1 reads the output;
* `Pid1ReadsSink`: PID 1 holds a readable description of the output pipe during setup.
-/

namespace ProvableZdr.Gate.Proof.Sub.ChildExec.Pipes
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs
open Extra.ChildTrack

/-! ## Copied: the request at a fork is unique

Copy of `sameRequest`, `forkData` and `forkRequestUnique`
(`proofs/ProvableZdr/Gate/Proof/Machine/Extra/EngineReplay/Fork.lean`), verbatim. -/

/-! ## The open facts -/

/-- PID 1 holds a readable description of the pipe. -/
def Pid1Reads (s : KernelState) (pipe : PipeId) : Prop :=
  ∃ n file, descriptorFile? s pid1 n = some file ∧ file.target = .pipe pipe ∧ file.Readable

/-- OPEN (setup frames): a reply or retry edge of the child's setup walk keeps the four pipe facts
of its attempt's channels. The edge is archived: both of its ends carry the invariant, PID 1 still
holds a read end of the output pipe after it, and the child has a resume context before it. -/
def SetupFrames : Prop :=
  ∀ {pre : List Edge} {fork : Edge} {past : List Edge} {e : Edge} {tid : Tid}
    {p : AttemptChannels} {req : ByteArray} {j k : Fin 4} {w w' : Cursor},
    Birth pre fork tid p →
    Walk rules tid p fork.after past (.setup j) e.before →
    Changes tid (.setup j) e (.setup k) → Holds rules tid p (.setup k) e.after →
    pipeCall e.decision → Engine.step P e.before e.decision = .next e.after e.events →
    Invariant installed ((pre ++ [fork]) ++ past) e.before w →
    Invariant installed ((pre ++ [fork]) ++ past ++ [e]) e.after w' →
    Pid1Reads e.after p.output →
    (∃ r, Extra.taskResume? e.before tid = some r) →
    PreparedAt p.input p.output req e.before → PreparedAt p.input p.output req e.after

/-- OPEN (child resumable in setup): along the archived setup tail of a child that stays
outstanding to its end and is live there (not exiting), the child has a resume context at the
start of each edge. Supplied by `setup_resumable` (`Sub/ExecIsolation/SetupFrames.lean`)
from `ChildPhases` and `ChildNoReturn`. -/
def SetupResumes : Prop :=
  ∀ {h : List Edge} {s : KernelState} {w : Cursor} {pre : List Edge} {fork : Edge}
    {tail past rest : List Edge} {e : Edge} {tid : Tid} {p : AttemptChannels},
    Invariant installed h s w → h = pre ++ fork :: tail → tail = past ++ e :: rest →
    Birth pre fork tid p →
    (∀ j ≤ tail.length, outstandingChild ((pre ++ [fork]) ++ tail.take j) = some tid) →
    (∃ task, s.external.task? tid = some task ∧ ∀ work, task.phase ≠ .exiting work) →
    ∃ r, Extra.taskResume? e.before tid = some r

/-- OPEN (PID-1 descriptors): while the child is in setup and still outstanding, PID 1 holds a
readable description of the attempt's output pipe (the read end of its `pipe2`, which it keeps to
drain the output). The child must stay outstanding along the tail: once it is gone the walk can sit
at `.setup j` vacuously, and PID 1's cleanup after reaping closes its read end. It is also resumable
before every tail edge (as `SetupResumes` gives), which PID 1's setup-site census takes. -/
def Pid1ReadsSink : Prop :=
  ∀ {h : List Edge} {s : KernelState} {w : Cursor} {pre : List Edge} {fork : Edge}
    {tail : List Edge} {tid : Tid} {p : AttemptChannels} {j : Fin 4},
    Invariant installed h s w → h = pre ++ fork :: tail → Birth pre fork tid p →
    (∀ j ≤ tail.length, outstandingChild ((pre ++ [fork]) ++ tail.take j) = some tid) →
    (∀ past e rest, tail = past ++ e :: rest → ∃ r, Extra.taskResume? e.before tid = some r) →
    Walk rules tid p fork.after tail (.setup j) s →
    Pid1Reads s p.output

/-- The child stays outstanding along every prefix `past ++ [e]` of an outstanding tail. -/
theorem current_prefix {pre : List Edge} {fork : Edge} {tail past rest : List Edge} {e : Edge}
    {tid : Tid} (at_ : tail = past ++ e :: rest)
    (current : ∀ j ≤ tail.length, outstandingChild ((pre ++ [fork]) ++ tail.take j) = some tid) :
    ∀ j ≤ (past ++ [e]).length,
      outstandingChild ((pre ++ [fork]) ++ (past ++ [e]).take j) = some tid := by
  intro j hj
  have split : tail = (past ++ [e]) ++ rest := by simp [at_]
  have htake : (past ++ [e]).take j = tail.take j := by
    rw [split, List.take_append_of_le_length hj]
  rw [htake]
  exact current j (by rw [split, List.length_append]; omega)

/-- The child is resumable before every edge of a prefix `past ++ [e]` of a resumable tail. -/
theorem resumable_prefix {tail past rest : List Edge} {e : Edge} {tid : Tid}
    (at_ : tail = past ++ e :: rest)
    (resumable : ∀ past e rest, tail = past ++ e :: rest → ∃ r, Extra.taskResume? e.before tid = some r) :
    ∀ past' e' rest', past ++ [e] = past' ++ e' :: rest' →
      ∃ r, Extra.taskResume? e'.before tid = some r := by
  intro past' e' rest' eq
  apply resumable past' e' (rest' ++ rest)
  rw [at_, show past ++ e :: rest = (past ++ [e]) ++ rest by simp, eq]
  simp

/-- OPEN (execve frame): the child's exec edge keeps a reader that PID 1 holds and both queues.
The new image keeps the child's descriptors 0-2 and PID 1's table, and `execve` transfers no
bytes, so the input pipe (read by the child's fd 0) and the output pipe (read by PID 1) survive
with their queues. -/
def ExecPipeContents : Prop :=
  ∀ {h : List Edge} {s : KernelState} {w : Cursor} {answers : List Syscalls.Answer}
    {u : KernelState} {es : List Event} {pre : List Edge} {fork : Edge} {tail : List Edge}
    {tid : Tid} {p : AttemptChannels} {req : ByteArray},
    Invariant installed h s w → MachineInv s → h = pre ++ fork :: tail → Birth pre fork tid p →
    Walk rules tid p fork.after tail (.setup 3) s →
    executed ⟨s, .reply answers, u, es⟩ tid = true →
    Engine.step P s (.reply answers) = .next u es →
    Pid1Reads s p.output →
    PreparedAt p.input p.output req s → PipeContents p.input p.output req u

/-- The setup frames along an archived walk: every reply or retry edge of the tail is archived in
`h`, so both of its ends carry the invariant, and PID 1's read end of the output pipe survives it
(`Pid1ReadsSink` at its target), and the child, outstanding along the tail and live at its end, is
resumable before it (`SetupResumes`). -/
theorem setup_calls (setup : SetupFrames) (resumes : SetupResumes) (sink : Pid1ReadsSink)
    {h : List Edge} {s : KernelState} {w : Cursor} {pre : List Edge} {fork : Edge}
    {tail : List Edge} {tid : Tid} {p : AttemptChannels} {req : ByteArray}
    (inv : Invariant installed h s w) (split : h = pre ++ fork :: tail) (birth : Birth pre fork tid p)
    (current : ∀ j ≤ tail.length, outstandingChild ((pre ++ [fork]) ++ tail.take j) = some tid)
    (live : ∃ task, s.external.task? tid = some task ∧ ∀ work, task.phase ≠ .exiting work) :
    SetupPipeCalls pre fork tail tid p p.input p.output req := by
  have resumable : ∀ past e rest, tail = past ++ e :: rest → ∃ r, Extra.taskResume? e.before tid = some r :=
    fun _ _ _ at_ => resumes inv split at_ birth current live
  intro past e rest at_ j k walk changed held call step w invAt
  have full : h = ((pre ++ [fork]) ++ past) ++ e :: rest := by
    simp [split, at_, List.append_assoc]
  obtain ⟨w', invAfter⟩ := Contracts.Reply.after_edge inv full
  have walkAfter : Walk rules tid p fork.after (past ++ [e]) (.setup k) e.after :=
    Walk.step walk step changed held
  have reads := sink invAfter (by simp [List.append_assoc]) birth (current_prefix at_ current)
    (resumable_prefix at_ resumable) walkAfter
  exact setup birth walk changed held call step invAt invAfter reads
    (resumes inv split at_ birth current live)

/-- The child is live at its exec edge: it is current with its pending `execve`. -/
theorem live_at_exec {s u : KernelState} {answers : List Syscalls.Answer} {es : List Event} {tid : Tid}
    (mi : MachineInv s) (hit : executed ⟨s, .reply answers, u, es⟩ tid = true) :
    ∃ task, s.external.task? tid = some task ∧ ∀ work, task.phase ≠ .exiting work := by
  obtain ⟨call, _⟩ := pending_at_exec mi hit
  obtain ⟨_, found, phase⟩ := pendingSyscall_lookup call
  exact ⟨call.task, found, fun work ph => by rw [ph] at phase; cases phase⟩

/-! ## The fork of the child track is the given fork -/

/-! ## The step form -/

/-! ## The trace leaf -/

/-! ### Copied (adapted): the projection's fork with its continuity

Copied (adapted, cited): the main proof's `stdio_at_projection` (`Machine/Extra/ChildExecProjection.lean`) and
the coordinate part of `channels_at_projected_exec` (`Machine/Extra/ChildExecAttempt.lean`). The
fork is `record_at_exec`'s own, placed in the attempt window by the child-free start, so its
outstanding-child continuity is kept (`MatchedFork` drops it). -/

theorem matched_live {tr : Trace} {q : Spec.Gate.Attempt} {idx : Nat} {run : ChildRun}
    {w answers s u es} (valid : (monAt installed tr.edges).valid = true)
    (quiet : ∀ k < tr.edges.length, Launch.Send82Quiet (monAt installed (tr.edges.take k)))
    (index : (monAt installed tr.edges).attempts[idx]? = some q)
    (projection : childProjection tr q = some run) (start : run.jointStart = some u)
    (pos : tr.edges[projectionExecIndex tr q run.tid]? = some ⟨s, .reply answers, u, es⟩)
    (inv : Invariant installed (tr.edges.take (projectionExecIndex tr q run.tid)) s w)
    (mi : MachineInv s) (old : Extra.ChildTrack rules (tr.edges.take (projectionExecIndex tr q run.tid)) s)
    (hit : executed ⟨s, .reply answers, u, es⟩ run.tid = true) :
    ∃ pre f tail p, tr.edges.take (projectionExecIndex tr q run.tid) = pre ++ f :: tail ∧
      Birth pre f run.tid p ∧ p.attempt = idx ∧ p.input = run.source ∧ p.output = run.sink ∧
      Walk rules run.tid p f.after tail (.setup 3) s ∧
      ∀ j ≤ tail.length, outstandingChild ((pre ++ [f]) ++ tail.take j) = some run.tid := by
  let n := q.finishAt.getD tr.edges.length + 1
  let j := projectionExecIndex tr q run.tid
  let b := q.beginAt + 1
  let base := (tr.edges.take n).take b
  let window := attemptEdges tr q
  let k := j - b
  obtain ⟨lo, hi⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildExecProjection
    ProvableZdr.Gate.Proof.Extra.ChildTrack.exec_range) projection start
  change b ≤ j at lo
  change j < (tr.edges.take n).length at hi
  have bk : b + k = j := by dsimp [k]; omega
  have bl : base.length = b := by
    simpa only [base, List.length_take] using Nat.min_eq_left (Nat.le_trans lo (Nat.le_of_lt hi))
  have whole : base ++ window = tr.edges.take n := List.take_append_drop b (tr.edges.take n)
  have absolute : (tr.edges.take n)[j]? = some ⟨s, .reply answers, u, es⟩ := by
    rw [List.getElem?_take, ite_eq_left (by simp only [List.length_take] at hi; omega)]
    exact pos
  have atEdge : window[k]? = some ⟨s, .reply answers, u, es⟩ := by
    rw [← whole, List.getElem?_append_right (bl ▸ lo), bl] at absolute
    exact absolute
  have notEmpty : window ≠ [] := fun eq => by simp [eq] at atEdge
  have empty := Launch.attempt_begin_no_child installed tr valid quiet index notEmpty
  change outstandingChild base = none at empty
  have frontCut : tr.edges.take j = base ++ window.take k := by
    have limit : j ≤ n := by simp only [List.length_take] at hi; omega
    have eq := congrArg (List.take j) whole
    rw [List.take_take, Nat.min_eq_left limit] at eq
    rw [← eq, ← bk, ← bl, List.take_length_add_append]
  obtain ⟨pre, f, tail, p, cut, birth, live, walk⟩ := record_at_exec inv mi old hit
  obtain ⟨prior, preAt, past⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildExecProjection
    ProvableZdr.Gate.Proof.Extra.ChildTrack.fork_after_start) (frontCut.symm.trans cut) empty live
  subst preAt
  let suffix := tail ++ window.drop k
  have attempt : window = prior ++ f :: suffix := by
    rw [← List.take_append_drop k window, past]; simp [suffix, List.append_assoc]
  have hist : tr.edges = base ++ prior ++ f :: (suffix ++ tr.edges.drop n) := by
    calc
      tr.edges = tr.edges.take n ++ tr.edges.drop n := (List.take_append_drop n tr.edges).symm
      _ = _ := by rw [← whole, attempt]; simp [List.append_assoc]
  obtain ⟨args, called⟩ := birth.2.2.1
  have positive := birth.2.1
  obtain ⟨_, _, _, _, activeAt, _, pipesAt⟩ :=
    Launch.attempt_fork_window installed tr valid quiet index attempt called rfl rfl rfl (by omega)
  obtain ⟨q0, active, record, _, input, output, _⟩ := birth.2.2.2.2.1
  have atFork := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildMarkerHistory
    ProvableZdr.Gate.Proof.Extra.ChildTrack.take_after_fork) attempt rfl rfl hist (k := 0) (Nat.zero_le _)
  simp only [Nat.add_zero, List.take_zero, List.append_nil] at atFork
  have kl : k < window.length := (List.getElem?_eq_some_iff.mp atEdge).1
  have atIdx := (activeAt (prior.length + 1)
    (by simp only [suffix, List.length_append, List.length_drop]; omega)).1
  rw [← Nat.add_assoc, atFork, active] at atIdx
  cases Option.some.inj atIdx
  obtain ⟨after, lookup, pipes, _⟩ := pipesAt 0 (Nat.zero_le _)
  simp only [Nat.add_zero, atFork] at lookup
  cases Option.some.inj (record.symm.trans lookup)
  obtain ⟨i, o⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildExecAttempt
    ProvableZdr.Gate.Proof.Extra.ChildTrack.projection_pipes) projection
  rw [pipes, i] at input
  rw [pipes, o] at output
  exact ⟨_, f, tail, p, cut, birth, rfl, (Option.some.inj input).symm, (Option.some.inj output).symm,
    walk, live⟩

/-! ### The leaf -/

/-- `GateContract.exec_launch_state.pipeEvidence`, from the three open facts: the wiring
(`stdio_at_projection` for the descriptors and the fork, `fork_inputs` for the request, the image
for the engine) with the four pipe facts carried from the fork through setup and the exec edge. -/
theorem pipeEvidence_of (setup : SetupFrames) (resumes : SetupResumes) (execEdge : ExecPipeContents)
    (sink : Pid1ReadsSink)
    {tr : Trace} {idx : Nat} {q : Spec.Gate.Attempt} {a : Inputs} {run : ChildRun} {exec : Edge}
    {last : KernelState} {cursor sourceCursor : Cursor} {l : Loader.Launch} {r : Syscalls.Result}
    (inv : Invariant installed tr.edges last cursor)
    (attempt : (monAt installed tr.edges).attempts[idx]? = some q)
    (projection : childProjection tr q = some run) (actual : run.jointStart = some exec.after)
    (index : tr.edges[projectionExecIndex tr q run.tid]? = some exec)
    (hit : executed exec run.tid = true)
    (step : Engine.step P exec.before exec.decision = .next exec.after exec.events)
    (sourceInv : Invariant installed (tr.edges.take (projectionExecIndex tr q run.tid)) exec.before
      sourceCursor)
    (sourceMachine : MachineInv exec.before)
    (link : Contracts.Reply.LoadKeyLink tr)
    (load : loadKeys (received installed tr) = some (a.kw, a.keys, a.rest))
    (weights : weightsOf (received installed tr) = some (a.weights, a.reqs))
    (request : RequestPath a.keys idx 0 a.reqs a.req)
    (imageEvidence : ∃ ch prior t proc, CommittedImage r run.tid l ch prior t proc)
    (returned : Engine.completeSyscall P exec.before run.tid r = .next exec.after exec.events) :
    ExecPipeEvidence a run exec.after := by
  obtain ⟨answers, decision⟩ := Quiet.executed_reply hit
  obtain ⟨s, d, u, es⟩ := exec
  change d = .reply answers at decision
  subst d
  obtain ⟨_, _, _, child, _⟩ := Extra.ChildTrack.pending_at_exec sourceMachine hit
  have valid : (monAt installed tr.edges).valid = true := inv.endpoint.monitor
  have quiet := fun k (bound : k < tr.edges.length) =>
    Launch.send82Quiet_of_invariant inv k (Nat.le_of_lt bound)
  obtain ⟨stdin, stdout, _, _⟩ :=
    stdio_at_projection valid quiet attempt projection actual index sourceInv sourceMachine
      sourceInv.sourceFacts.extra.childTrack hit step
  obtain ⟨pre, fork, tail, p, cut, birth, atAttempt, input, output, walk, current⟩ :=
    matched_live valid quiet attempt projection actual index sourceInv sourceMachine
      sourceInv.sourceFacts.extra.childTrack hit
  obtain ⟨ch, prior, task, proc, img⟩ := imageEvidence
  have image := (installedEngine_of_return (e := ⟨s, .reply answers, u, es⟩) img returned).2
  have engine : childExecutable u run.tid = some 4 := by
    simp only [childExecutable, image.task, Option.bind_some, image.space]
    rfl
  let j := projectionExecIndex tr q run.tid
  change tr.edges.take j = pre ++ fork :: tail at cut
  have hist : tr.edges = (pre ++ [fork]) ++ (tail ++ tr.edges.drop j) := calc
    tr.edges = tr.edges.take j ++ tr.edges.drop j := (List.take_append_drop j tr.edges).symm
    _ = _ := by rw [cut]; simp [List.append_assoc]
  have req := (fork_inputs hist (atAttempt ▸ birth.2.2.2.2.2.1) link load weights request).1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, closed, reader, ready, empty, _⟩ := id birth
  have anchor : PreparedAt p.input p.output p.request fork.after := ⟨closed, reader, ready, empty⟩
  have atCut (past : List Edge) (edge : Edge) (rest : List Edge) (at_ : tail = past ++ edge :: rest) :
      ∃ w, Invariant installed ((pre ++ [fork]) ++ past) edge.before w ∧
        SourceFacts ((pre ++ [fork]) ++ past) edge.before := by
    let prefix_ := (pre ++ [fork]) ++ past
    have full : tr.edges.take j = prefix_ ++ edge :: rest := by
      simp [cut, at_, prefix_, List.append_assoc]
    have pos : (tr.edges.take j)[prefix_.length]? = some edge := by rw [full]; simp
    obtain ⟨w, atEdge⟩ := sourceInv.prefix prefix_.length edge pos
    change Invariant _ ((tr.edges.take j).take prefix_.length) edge.before w at atEdge
    rw [full, List.take_left] at atEdge
    exact ⟨w, atEdge, atEdge.sourceFacts⟩
  have before := prepared_walk walk rfl anchor atCut
    (setup_calls setup resumes sink sourceInv cut birth current (live_at_exec sourceMachine hit))
  have reads := sink sourceInv cut birth current
    (fun _ _ _ at_ => resumes sourceInv cut at_ birth current (live_at_exec sourceMachine hit)) walk
  obtain ⟨reader', filled, empty'⟩ :=
    execEdge sourceInv sourceMachine cut birth walk hit step reads before
  rw [input] at before filled
  rw [output] at reader' empty'
  -- lean-x86: no joint pipe has a reader outside the model (`PipesInside`, kept by the exec
  -- edge), so the sink's reader is a modeled one.
  have inside := Extra.pipesInside_step sourceInv.sourceFacts.extra.pipesInside sourceInv
    sourceInv.sourceFacts step
  have modeled := (LinuxLemmas.Pipe.pipeHasReader_eq_modeled (inside.outside_false run.sink)).symm.trans reader'
  exact ⟨child, engine, stdin, stdout,
    exec_keeps_no_writer sourceMachine hit step before.1, modeled, req ▸ filled, empty'⟩

end ProvableZdr.Gate.Proof.Sub.ChildExec.Pipes
