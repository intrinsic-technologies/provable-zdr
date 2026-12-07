import ProvableZdr.Gate.Proof.Successor

namespace ProvableZdr.Gate.Proof.Sub.ParkedPid1
open Spec Spec.Gate LinuxUser LinuxUserPrelude

/-! Small transport facts shared by the launch parent-call rows.

The syscall-specific rows supply the kernel frame premises.  These lemmas keep those
premises explicit and discharge the purely logical bookkeeping around the frozen
attempt and lifetime records.
-/

private theorem extendedPos {α : Type} {xs : List α} {x y : α} {n : Nat}
    (pos : xs[n]? = some x) : (xs ++ [y])[n]? = some x := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp pos).choose]
  exact pos

theorem readChain_snoc {edges : List Edge} {sink : PipeId} {initial : List UInt8}
    {reads : List (Nat × ByteArray)} (chain : ReadChain edges sink initial reads)
    (edge : Edge) : ReadChain (edges ++ [edge]) sink initial reads := by
  induction chain with
  | nil => exact .nil _
  | read pos before after consume eof tail ih =>
    exact .read (extendedPos pos) before after consume eof ih

private theorem outputReader_snoc {a b : Trace} {q : Attempt} {sink : PipeId}
    {reader : OpenFileId} {edge : Edge}
    (edges : attemptEdges b q = attemptEdges a q ++ [edge])
    (old : OutputReader a q sink reader) : OutputReader b q sink reader := by
  obtain ⟨birth, member, call, bytes, empty⟩ := old.birth
  exact ⟨birth, edges ▸ List.mem_append_left _ member, call, bytes, empty⟩

theorem attemptDrain_snoc {a b : Trace} {q : Attempt} {run : ChildRun}
    {reader : OpenFileId} {edge : Edge}
    (old : AttemptDrain a q run reader)
    (edges : attemptEdges b q = attemptEdges a q ++ [edge])
    (noRead : sinkRead? reader run.sink edge = none) :
    AttemptDrain b q run reader := by
  have reads : drainReads b q reader run.sink = drainReads a q reader run.sink := by
    change attemptEdges b q = attemptEdges a q ++ [edge] at edges
    simp [drainReads, edges, List.zipIdx_append, List.filterMap_append, noRead]
  refine ⟨outputReader_snoc edges old.origin, ?_, ?_, ?_, ?_, ?_⟩
  · intro z member answers bytes resumed observed
    rw [edges] at member
    rcases List.mem_append.mp member with past | last
    · exact old.resumedRead z past answers bytes resumed observed
    · obtain rfl := List.mem_singleton.mp last
      rw [noRead] at observed
      contradiction
  · intro index chunk member
    obtain ⟨prior, less, z, call, pos, tail⟩ := old.readsAfterWait index chunk (reads ▸ member)
    exact ⟨prior, less, z, call, edges ▸ extendedPos pos, tail⟩
  · rw [edges, reads]
    exact readChain_snoc old.chain _
  · simpa only [reads] using old.output
  · simpa only [reads] using old.eof

/- A monitor update may change bookkeeping fields which are not read by the
   attempt trace predicates.  This relation names precisely the fields that
   those predicates inspect. -/
def AttemptTraceFields (q r : Attempt) : Prop :=
  q.beginAt = r.beginAt ∧ q.finishAt = r.finishAt ∧ q.t = r.t ∧
    q.pipes = r.pipes ∧ q.drained = r.drained ∧ q.output = r.output

theorem attemptEdges_of_traceFields {tr : Trace} {q r : Attempt}
    (fields : AttemptTraceFields q r) : attemptEdges tr q = attemptEdges tr r := by
  rcases fields with ⟨beginAt, finishAt, t, pipes, drained, output⟩
  simp [attemptEdges, beginAt, finishAt]

theorem attemptDrained_of_traceFields {q r : Attempt}
    (fields : AttemptTraceFields q r) : q.drained = r.drained :=
  fields.2.2.2.2.1

theorem outputReader_of_edges {a b : Trace} {q : Attempt} {sink : PipeId}
    {reader : OpenFileId} (edges : attemptEdges b q = attemptEdges a q)
    (old : OutputReader a q sink reader) : OutputReader b q sink reader := by
  obtain ⟨birth, member, call, bytes, empty⟩ := old.birth
  exact ⟨birth, edges ▸ member, call, bytes, empty⟩

theorem attemptDrain_of_edges {a b : Trace} {q : Attempt} {run : ChildRun}
    {reader : OpenFileId} (edges : attemptEdges b q = attemptEdges a q)
    (old : AttemptDrain a q run reader) : AttemptDrain b q run reader := by
  refine ⟨outputReader_of_edges edges old.origin, ?_, ?_, ?_, ?_, ?_⟩
  · intro z member answers bytes resumed observed
    exact old.resumedRead z (edges ▸ member) answers bytes resumed observed
  · intro j chunk member
    obtain ⟨k, lt, z, c, pos, tail⟩ := old.readsAfterWait j chunk (by
      simpa [drainReads, edges] using member)
    exact ⟨k, lt, z, c, edges ▸ pos, tail⟩
  · simpa [drainReads, edges] using old.chain
  · simpa [drainReads, edges] using old.output
  · simpa [drainReads, edges] using old.eof

theorem outputReader_of_traceFields {tr : Trace} {q r : Attempt} {sink : PipeId}
    {reader : OpenFileId} (fields : AttemptTraceFields q r)
    (old : OutputReader tr q sink reader) : OutputReader tr r sink reader := by
  have edges : attemptEdges tr q = attemptEdges tr r := by
    rcases fields with ⟨beginAt, finishAt, t, pipes, drained, output⟩
    simp [attemptEdges, beginAt, finishAt]
  obtain ⟨birth, member, call, bytes, empty⟩ := old.birth
  refine ⟨birth, ?_, call, bytes, empty⟩
  rw [edges] at member
  exact member

theorem attemptDrain_of_traceFields {tr : Trace} {q r : Attempt} {run : ChildRun}
    {reader : OpenFileId} (fields : AttemptTraceFields q r)
    (old : AttemptDrain tr q run reader) : AttemptDrain tr r run reader := by
  obtain ⟨beginAt, finishAt, t, pipes, drained, output⟩ := fields
  let fields' : AttemptTraceFields q r :=
    ⟨beginAt, finishAt, t, pipes, drained, output⟩
  have edges : attemptEdges tr q = attemptEdges tr r := by
    simp [attemptEdges, beginAt, finishAt]
  refine ⟨outputReader_of_traceFields fields' old.origin, ?_, ?_, ?_, ?_, ?_⟩
  · intro z member answers bytes resumed observed
    apply old.resumedRead z (by simpa [edges] using member) answers bytes resumed
    simpa [sinkRead?, edges, pipes] using observed
  · intro j chunk member
    obtain ⟨k, lt, z, c, pos, tail⟩ := old.readsAfterWait j chunk (by
      simpa [drainReads, edges, pipes] using member)
    exact ⟨k, lt, z, c, by simpa [edges] using pos, tail⟩
  · simpa [drainReads, edges, pipes] using old.chain
  · simpa [drainReads, edges, output] using old.output
  · simpa [drainReads, edges, drained] using old.eof

theorem outputReader_append {a b : Trace} {q : Attempt} {sink : PipeId}
    {reader : OpenFileId} {extra : List Edge}
    (edges : attemptEdges b q = attemptEdges a q ++ extra)
    (old : OutputReader a q sink reader) : OutputReader b q sink reader := by
  obtain ⟨birth, member, call, bytes, empty⟩ := old.birth
  exact ⟨birth, edges ▸ List.mem_append_left _ member, call, bytes, empty⟩

/- A row frame is the reusable part of the four transports.  It records how
   each successor row comes from its predecessor row, how its child projection
   is retained, and the process provenance supplied by the owner.  The frame
   leaves the fresh-projection branch explicit for the owner of that fact. -/
structure AttemptRowFrame {m : Model} {a b : Trace} (edge : Edge) : Prop where
  source : AttemptRefinement m a
  row : ∀ (j : Nat) (q : Attempt), (monitor m b).attempts[j]? = some q →
    ∃ q0, (monitor m a).attempts[j]? = some q0 ∧
      AttemptTraceFields q0 q ∧
      (attemptEdges b q = attemptEdges a q0 ∨
        attemptEdges b q = attemptEdges a q0 ++ [edge]) ∧
      (childProjection b q = childProjection a q0) ∧
      (∀ run z, childProjection b q = some run →
        beforeChild b q run.tid z → beforeChild a q0 run.tid z) ∧
      AttemptProcesses (attemptEdges b q) q
  noRead : ∀ reader sink, sinkRead? reader sink edge = none

theorem attempts_of_row_frame {m : Model} {a b : Trace} {edge : Edge}
    (frame : AttemptRowFrame (m := m) (a := a) (b := b) edge) :
    AttemptRefinement m b := by
  constructor
  · intro j q pos sink atSink
    obtain ⟨q0, pos0, fields, window, projection, before, processes⟩ :=
      frame.row j q pos
    have oldSink : q0.pipes[1]? = some sink := by
      simpa [fields.2.2.2.1] using atSink
    obtain ⟨reader, origin⟩ := frame.source.reader j q0 pos0 sink oldSink
    have sameQEdges : attemptEdges b q0 = attemptEdges b q :=
      attemptEdges_of_traceFields fields
    rcases window with stable | append
    · have originB0 := outputReader_of_edges (sameQEdges.trans stable) origin
      exact ⟨reader, outputReader_of_traceFields fields originB0⟩
    · have originB0 := outputReader_append (sameQEdges.trans append) origin
      exact ⟨reader, outputReader_of_traceFields fields originB0⟩
  · intro j q pos run projected
    obtain ⟨q0, pos0, fields, window, projection, before, processes⟩ :=
      frame.row j q pos
    obtain ⟨reader, old⟩ := frame.source.drain j q0 pos0 run
      (by simpa [projection] using projected)
    have sameQEdges : attemptEdges b q0 = attemptEdges b q :=
      attemptEdges_of_traceFields fields
    rcases window with stable | append
    · have drainB0 := attemptDrain_of_edges (sameQEdges.trans stable) old
      exact ⟨reader, attemptDrain_of_traceFields fields drainB0⟩
    · have drainB0 := attemptDrain_snoc old (sameQEdges.trans append)
        (frame.noRead reader run.sink)
      exact ⟨reader, attemptDrain_of_traceFields fields drainB0⟩
  · intro j q pos drained run projected
    obtain ⟨q0, pos0, fields, window, projection, before, processes⟩ :=
      frame.row j q pos
    obtain ⟨reader, origin, turns⟩ := frame.source.beforeWaitDrained j q0 pos0
      (by simpa [← attemptDrained_of_traceFields fields] using drained) run
      (by simpa [projection] using projected)
    have sameQEdges : attemptEdges b q0 = attemptEdges b q :=
      attemptEdges_of_traceFields fields
    rcases window with stable | append
    · have originB0 := outputReader_of_edges (sameQEdges.trans stable) origin
      exact ⟨reader, outputReader_of_traceFields fields originB0, fun z member actor =>
        turns z (before run z projected member) actor⟩
    · have originB0 := outputReader_append (sameQEdges.trans append) origin
      exact ⟨reader, outputReader_of_traceFields fields originB0,
        fun z member actor => turns z (before run z projected member) actor⟩
  · intro j q pos
    obtain ⟨q0, pos0, fields, window, projection, before, processes⟩ :=
      frame.row j q pos
    exact processes

end ProvableZdr.Gate.Proof.Sub.ParkedPid1
