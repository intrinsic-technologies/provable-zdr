import ProvableZdr.Spec.Gate.Statements
import ProvableZdr.Gate.Proof.ReleaseSites
import LinuxUserProofs.Process.EngineProjection

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude

def descriptorId (s : KernelState) (tid : Tid) (fd : Nat) : Option OpenFileId := do
  let task ← s.external.task? tid
  let table ← s.external.fileTable? task.fileTable
  return (← table.descriptors.get? fd).openFileId

/-- On resume the kernel uses the original open file description. -/
def callFileId (e : Edge) (c : Call) : Option OpenFileId := do
  match e.decision with
  | .resume tid _ =>
    let task ← e.before.external.task? tid
    (← task.heldWait).references.head?
  | _ => descriptorId e.before c.tid (c.args.arg1.setWidth 32).toNat

structure OutputReader (tr : Trace) (q : Attempt) (sink : PipeId) (reader : OpenFileId) : Prop where
  birth : ∃ e ∈ attemptEdges tr q, ∃ c fdBytes,
    e.call = some c ∧ c.tid = pid1 ∧ createdPipe e c = some sink ∧
    memory e.after pid1 c.args.arg1.toNat 4 = some fdBytes ∧
    descriptorId e.after pid1 (little fdBytes) = some reader ∧
    Llama2c.pipeBytes e.after sink = []

/-- The queue at the exec or final projected child edge. A kill before exec uses
the empty queue allocated by pipe2. -/
def cutQueue (run : ChildRun) : List UInt8 :=
  match run.jointStart with
  | none => []
  | some joint => Llama2c.pipeBytes ((run.steps.getLast?.map Edge.after).getD joint) run.sink

/-- Only the monitor's successful positive-capacity reads on this pipe lifetime. -/
def sinkRead? (reader : OpenFileId) (sink : PipeId) (e : Edge) : Option ByteArray := do
  let c ← e.call
  guard (c.tid == pid1 && c.nr == 0 && c.args.arg3 != 0 && callFileId e c == some reader)
  let opened ← e.callFile c
  guard (opened.target == .pipe sink && decide opened.Readable)
  returnedBytes e c c.args.arg2

/-- Indexed reads in execution order, including the empty chunk on EOF. Indices
are relative to the request lifetime, just as for the child's projection. -/
def drainReads (tr : Trace) (q : Attempt) (reader : OpenFileId) (sink : PipeId) :=
  (attemptEdges tr q).zipIdx.filterMap fun (e,j) =>
    (sinkRead? reader sink e).map fun bytes => (j, bytes)

/-- One kernel read consumes the reported prefix and leaves the unread suffix.
The input queue to the next read equals this suffix, across intervening edges. -/
inductive ReadChain (edges : List Edge) (sink : PipeId) :
    List UInt8 → List (Nat × ByteArray) → Prop
  | nil (rest) : ReadChain edges sink rest []
  | read {j bytes e before after reads} :
      edges[j]? = some e →
      Llama2c.pipeBytes e.before sink = before →
      Llama2c.pipeBytes e.after sink = after →
      before = bytes.toList ++ after →
      (bytes.size = 0 → after = []) →
      ReadChain edges sink after reads →
      ReadChain edges sink before ((j,bytes)::reads)

theorem ReadChain.complete {edges sink initial reads}
    (chain : ReadChain edges sink initial reads) {j}
    (eof : reads.getLast? = some (j, ByteArray.empty)) :
    initial = reads.flatMap (fun x => x.2.toList) := by
  induction chain with
  | nil => contradiction
  | @read idx bytes e before after reads atEdge old new consume empty tail ih =>
    cases reads with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq, Prod.mk.injEq] at eof
      obtain ⟨_, rfl⟩ := eof
      simpa [empty rfl] using consume
    | cons first rest =>
      have last : (first :: rest).getLast? = some (j, ByteArray.empty) := eof
      simpa only [List.flatMap_cons] using consume.trans (congrArg (bytes.toList ++ ·) (ih last))

/-- Match the saved syscall to the blocked operation used by resumeStep. The
two scalar pipe cases record the actual held file description and saved buffer. -/
def WaitMatches (entry : SyscallEntry) (reason : Wait) : Prop :=
  let nr := (Engine.syscallNumber entry.context).toNat
  let a := Engine.syscallArguments entry.context
  match reason with
  | .sleep sleep => nr = 230 ∧ a.arg1 = 1 ∧ a.arg2 = 1 ∧ sleep.remainder = none ∧ reason.references = []
  | .child (.pid child) status usage =>
    nr = 61 ∧ a.arg1 = BitVec.ofNat 64 child.val ∧ a.arg2 = status ∧ a.arg3 = 0 ∧
    a.arg4 = usage ∧ reason.references = []
  | .pipeRead file buffer count =>
    nr = 0 ∧ buffer = a.arg2 ∧ count ≤ a.arg3.toNat ∧ reason.references = [file]
  | .pipeWrite file buffer count written =>
    nr = 1 ∧ buffer.toNat = a.arg2.toNat + written ∧ count + written ≤ a.arg3.toNat ∧ reason.references = [file]
  | _ => False

/-- Both the saved register record and the held wait are obtained from the same
PID 1 task at the source of the accepted resume. -/
structure ResumedWait (e : Edge) (entry : SyscallEntry) (reason : Wait) : Prop where
  task : ∃ t, e.before.external.task? pid1 = some t ∧ t.phase = .blocked entry reason ∧ t.heldWait = some reason
  syscall : ∃ c, e.call = some c ∧ c.tid = pid1 ∧ c.nr = (Engine.syscallNumber entry.context).toNat ∧
    c.args = Engine.syscallArguments entry.context
  matchesCall : WaitMatches entry reason

/-- The release obtains this witness incrementally from pipe2, fork/exec, wait4,
and reads. Every reference is to a concrete edge of this attempt. -/
structure AttemptDrain (tr : Trace) (q : Attempt) (run : ChildRun) (reader : OpenFileId) : Prop where
  origin : OutputReader tr q run.sink reader
  resumedRead : ∀ e ∈ attemptEdges tr q, ∀ answers bytes, e.decision = .resume pid1 answers →
    sinkRead? reader run.sink e = some bytes →
    ∃ entry buffer count, ResumedWait e entry (.pipeRead reader buffer count)
  readsAfterWait : ∀ j chunk, (j,chunk) ∈ drainReads tr q reader run.sink →
    ∃ k < j, ∃ e c, (attemptEdges tr q)[k]? = some e ∧ e.call = some c ∧
      c.tid = pid1 ∧ c.nr = 61 ∧ c.args.arg1 = BitVec.ofNat 64 run.tid.val ∧
      c.result = some (Int.ofNat run.tid.val)
  chain : ReadChain (attemptEdges tr q) run.sink (cutQueue run) (drainReads tr q reader run.sink)
  output : q.output = octets ((drainReads tr q reader run.sink).flatMap fun x => x.2.toList)
  eof : q.drained = true → ∃ j, (drainReads tr q reader run.sink).getLast? = some (j, ByteArray.empty)

/-- Match the selected edges of the frozen projection, including idle child
notification. The importable downstream ChildSink predicate unfolds to this. -/
def childSelected (tid : Tid) (e : Edge) : Bool :=
  match e.decision with
  | .run _ => e.before.external.current == some tid
  | .reply _ => e.before.external.current == some tid ||
      (e.before.external.current.isNone && e.before.external.notifyingChild == some tid.toProcessId)
  | .schedule t | .resume t _ => t == tid
  | _ => false

def beforeChild (tr : Trace) (q : Attempt) (tid : Tid) (e : Edge) : Prop :=
  let es := attemptEdges tr q
  let interleaving := (((deadlinePrefix tid es).getD es).dropWhile (fun x => !executed x tid)).drop 1
  ∃ pre between next post, interleaving = pre ++ e :: (between ++ next :: post) ∧
    childSelected tid e = false ∧ childSelected tid next = true

/-- Recover PID 1's PC when the current processor belongs to the child. -/
def parentPC (s : KernelState) : Option Nat := do
  let t ← s.external.task? pid1
  match t.phase with
  | .user => return s.RIP.toNat
  | .parked ctx => return ctx.RIP.toNat
  | .blocked ent _ | .syscall ent | .interrupted ent _ => return ent.returnPoint.rip.toNat
  | _ => none

/-- On a collected normal path the parent keeps its output reader. It may close
the paired writer while the child runs. A close of a different request pipe
does not refer to the output sink. -/
structure BeforeWait (e : Edge) (sink : PipeId) (reader : OpenFileId) : Prop where
  control : ∃ pc, parentPC e.before = some pc ∧
    ((ReleasePC.parentStart ≤ pc ∧ pc ≤ ReleasePC.parentWait) ∨ pc ∈ ReleasePC.parentWrappers)
  readerFd : ∃ fd file, descriptorId e.before pid1 fd = some reader ∧
    e.before.external.openFiles.openFiles.get? reader = some file ∧ file.target = .pipe sink ∧ file.Readable
  calls : ∀ c, e.call = some c → c.tid = pid1 → c.nr ∈ [3, 61, 62, 230]
  resume : ∀ answers, e.decision = .resume pid1 answers → ∃ entry reason,
    ResumedWait e entry reason ∧ reason.references = [] ∧
    ((∃ sleep, reason = .sleep sleep) ∨ ∃ tid status usage, reason = .child (.pid tid) status usage)
  close : ∀ c file, e.call = some c → c.tid = pid1 → c.nr = 3 → e.callFile c = some file →
    (∃ p, file.target = .pipe p) ∧ callFileId e c ≠ some reader ∧ (file.target = .pipe sink → file.Writable)

/-- Evidence from this request's actual return edges. An older request can use
the same numeric PID after wait4 has reaped its child. -/
structure AttemptProcesses (edges : List Edge) (q : Attempt) : Prop where
  child : ∀ tid, q.child = some tid → 1 < tid.val ∧ tid.val < pidMaxLimit ∧
    ∃ e ∈ edges, ∃ c, e.call = some c ∧ c.tid = pid1 ∧ c.nr = 57 ∧
      c.result = some (Int.ofNat tid.val)
  prepareFailed : q.setupFailed = true → q.child = none ∧
    ∀ e ∈ edges, ∀ c, e.call = some c → c.tid = pid1 → c.nr ≠ 57
  forkFailed : q.parentFailed = true → q.setupFailed = false → q.child = none ∧
    ∃ e ∈ edges, ∃ c n, e.call = some c ∧ c.tid = pid1 ∧ c.nr = 57 ∧
      c.result = some n ∧ n < 0
  kill : ∀ n, q.kill = some n → ∃ tid, q.child = some tid ∧
    ∃ e ∈ edges, ∃ c, e.call = some c ∧ c.tid = pid1 ∧ c.nr = 62 ∧
      c.args.arg1 = BitVec.ofNat 64 tid.val ∧ c.args.arg2 = 9 ∧ c.result = some n

structure AttemptRefinement (model : Model) (tr : Trace) : Prop where
  reader : ∀ (i : Nat) q, (monitor model tr).attempts[i]? = some q → ∀ sink, q.pipes[1]? = some sink →
    ∃ reader, OutputReader tr q sink reader
  drain : ∀ (i : Nat) q, (monitor model tr).attempts[i]? = some q → ∀ run,
    childProjection tr q = some run → ∃ reader, AttemptDrain tr q run reader
  beforeWaitDrained : ∀ (i : Nat) q, (monitor model tr).attempts[i]? = some q →
    q.drained = true → ∀ run, childProjection tr q = some run →
    ∃ reader, OutputReader tr q run.sink reader ∧
      ∀ e, beforeChild tr q run.tid e → e.actor = some pid1 → BeforeWait e run.sink reader

  processes : ∀ (i : Nat) q, (monitor model tr).attempts[i]? = some q →
    AttemptProcesses (attemptEdges tr q) q

/-- All attempt observations depend only on accepted edges. A final gap has no
corresponding syscall, pipe snapshot, or frame. -/
theorem AttemptRefinement.of_edges {m} {a b : Trace} (same : a.edges = b.edges)
    (ref : AttemptRefinement m a) : AttemptRefinement m b := by
  cases a; cases b; cases same
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i q pos sink found
    obtain ⟨r, born⟩ := ref.reader i q pos sink found
    exact ⟨r, ⟨born.birth⟩⟩
  · intro i q pos run proj
    obtain ⟨r, h⟩ := ref.drain i q pos run proj
    exact ⟨r, ⟨⟨h.origin.birth⟩, h.resumedRead, h.readsAfterWait, h.chain, h.output, h.eof⟩⟩
  · intro i q pos drained run proj
    obtain ⟨r, born, turns⟩ := ref.beforeWaitDrained i q pos drained run proj
    exact ⟨r, ⟨born.birth⟩, turns⟩
  · exact ref.processes

end ProvableZdr.Gate.Proof
