import ProvableZdr.Gate.TraceProofs.ProjectionPrefix

/-! # The descriptor relation carried by `NextSource.files`

A scalar `read` returns the size of the first queued chunk, and `open` returns the lowest free
descriptor slot. Equal input bytes and equal open descriptions therefore do not determine the
result of either call. The replay record carries three more observations of the joint engine and
its standalone run: the objects behind descriptors 0 to 4, the installed slots
of the two descriptor tables below the descriptor limit, and the chunk layout of the input pipe.

`FileRows` names what one kernel contributes to the relation, so that a step of either machine
that keeps those rows keeps the relation. -/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate LinuxUser LinuxUserPrelude

/-- The standalone launch assigns fixed IDs to stdin and stdout. Inodes retain their IDs. -/
def jointTarget (run : ChildRun) : OpenTarget → OpenTarget
  | .pipe id => .pipe (if id = soloPorts.source then run.source else if id = soloPorts.sink then run.sink else id)
  | target => target

/-- Compare resolved descriptors, including absence on either side. The fd set is the union
of the argument policies for the engine's descriptor-taking syscalls. -/
def ReplyFdTargets (run : ChildRun) (j s : KernelState) : Prop :=
  ∀ fd ∈ ([0,1,2,3,4] : List Nat),
    (descriptorFile? j run.tid fd).map OpenFile.target =
      (descriptorFile? s run.tid fd).map (fun file => jointTarget run file.target)

/-- Track the bit from which the allocator computes occupancy: lean-x86 keeps no
reserved slots, so a slot is occupied exactly when a descriptor is installed in it. Below the
engine's descriptor limit no allocation can need growth (`initialCapacity` is 64), so the
high-water mark is not observed. The value is independent of the file-table IDs and capacity. -/
def OpenSlotBits (a b : FileTable) : Prop :=
  ∀ n < Llama2c.nofileLimit,
    (a.descriptors.get? n).isSome = (b.descriptors.get? n).isSome

/-- A scalar read observes the boundaries between payloads on a partial copy. The joint input
pipe holds at most one chunk: the gate queues its whole input as one chunk before fork
(`stdinWriteChunk`), and a read only removes chunks (`consume_length_le`). So neither queue is
full (`StdinReadLayout.jointRoom`, `StdinReadLayout.soloRoom`). -/
def StdinReadLayout (run : ChildRun) (j s : KernelState) : Prop :=
  ∃ p q, j.external.pipe? run.source = some p ∧ s.external.pipe? soloPorts.source = some q ∧
    p.buffers.map LinuxUser.Pipe.Buffer.bytes = q.buffers.map LinuxUser.Pipe.Buffer.bytes ∧
    p.buffers.length ≤ 1

/-- A read only removes chunks. -/
theorem consume_length_le (p : LinuxUser.Pipe) (n : Nat) :
    (p.consume n).buffers.length ≤ p.buffers.length := by
  have go : ∀ (bs : List LinuxUser.Pipe.Buffer) (n : Nat),
      (LinuxUser.Pipe.consume.go bs n).length ≤ bs.length := by
    intro bs
    induction bs with
    | nil => intro n; simp [LinuxUser.Pipe.consume.go]
    | cons b rest ih =>
      intro n
      simp only [LinuxUser.Pipe.consume.go]
      split
      · exact Nat.le_succ_of_le (ih _)
      · simp
  exact go p.buffers n

/-- A queue of at most one chunk is not full. -/
theorem notFull_of_single {p : LinuxUser.Pipe} (one : p.buffers.length ≤ 1) : p.isFull = false := by
  have room : LinuxUser.Pipe.slots - p.buffers.length ≠ 0 := by
    change 16 - p.buffers.length ≠ 0
    omega
  simp only [LinuxUser.Pipe.isFull,LinuxUser.Pipe.freeSlots,beq_eq_false_iff_ne]
  exact room

/-- The joint input queue is not full. -/
theorem StdinReadLayout.jointRoom {run : ChildRun} {j s : KernelState} (layout : StdinReadLayout run j s)
    {jq : LinuxUser.Pipe} (found : j.external.pipe? run.source = some jq) : jq.isFull = false := by
  obtain ⟨p,_,jp,_,_,one⟩ := layout
  cases found.symm.trans jp
  exact notFull_of_single one

/-- The two descriptor tables of the engine have the same installed slots below the descriptor
limit. -/
def OpenSlotBitsAt (tid : Tid) (j s : KernelState) : Prop :=
  ∀ {jt st a b}, j.external.task? tid = some jt → s.external.task? tid = some st →
    j.external.fileTable? jt.fileTable = some a → s.external.fileTable? st.fileTable = some b →
    OpenSlotBits a b

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay
open Spec Spec.Gate LinuxUser LinuxUserPrelude

/-- The descriptor relation between the joint engine and its standalone run: descriptors 0 to 4
name the same objects up to the renaming of the two pipes, the descriptor tables have the same
installed slots, and the input pipes have the same chunk layout. It reads the run's
thread and pipe IDs only, so it is unchanged when the run gains a step. -/
abbrev FilePair (run : ChildRun) (j s : KernelState) : Prop :=
  Src.ReplyFdTargets run j s ∧ Src.OpenSlotBitsAt run.tid j s ∧ Src.StdinReadLayout run j s

theorem FilePair.targets {run : ChildRun} {j s : KernelState} (pair : FilePair run j s) :
    Src.ReplyFdTargets run j s := pair.1

theorem FilePair.slots {run : ChildRun} {j s : KernelState} (pair : FilePair run j s) :
    Src.OpenSlotBitsAt run.tid j s := pair.2.1

theorem FilePair.stdin {run : ChildRun} {j s : KernelState} (pair : FilePair run j s) :
    Src.StdinReadLayout run j s := pair.2.2

/-- The rows of one kernel that the relation reads: the engine's descriptor table, the objects
behind its descriptors, and the input pipe. `u` has the rows of `k`. -/
structure FileRows (tid : Tid) (source : PipeId) (k u : KernelState) : Prop where
  table : ((u.external.task? tid).bind fun t => u.external.fileTable? t.fileTable) =
    (k.external.task? tid).bind fun t => k.external.fileTable? t.fileTable
  targets : ∀ fd, (descriptorFile? u tid fd).map OpenFile.target =
    (descriptorFile? k tid fd).map OpenFile.target
  pipe : u.external.pipe? source = k.external.pipe? source

/-- The engine's descriptor table, the open descriptions and the pipes determine the rows. -/
theorem FileRows.ofRows {tid : Tid} {source : PipeId} {k u : KernelState}
    (table : ((u.external.task? tid).bind fun t => u.external.fileTable? t.fileTable) =
      (k.external.task? tid).bind fun t => k.external.fileTable? t.fileTable)
    (files : u.external.openFiles = k.external.openFiles)
    (pipes : u.external.pipes = k.external.pipes) : FileRows tid source k u := by
  refine ⟨table,fun fd => ?_,by simp only [KernelData.pipe?,pipes]⟩
  have split (x : KernelState) : descriptorFile? x tid fd =
      (((x.external.task? tid).bind fun t => x.external.fileTable? t.fileTable).bind
        fun table => table.descriptors.get? fd).bind
        fun entry => x.external.openFiles.openFiles.get? entry.openFileId := by
    simp only [descriptorFile?,Option.bind_eq_bind,Option.bind_assoc]
  rw [split,split,table,files]

/-- The engine's descriptor table, the open descriptions that its descriptors name, and the input
pipe determine the rows. -/
theorem FileRows.ofHeld {tid : Tid} {source : PipeId} {k u : KernelState}
    (table : ((u.external.task? tid).bind fun t => u.external.fileTable? t.fileTable) =
      (k.external.task? tid).bind fun t => k.external.fileTable? t.fileTable)
    (files : ∀ {t tab fd e}, k.external.task? tid = some t → k.external.fileTable? t.fileTable = some tab →
      tab.descriptors.get? fd = some e →
      u.external.openFiles.openFiles.get? e.openFileId = k.external.openFiles.openFiles.get? e.openFileId)
    (pipe : u.external.pipe? source = k.external.pipe? source) : FileRows tid source k u := by
  refine ⟨table,fun fd => ?_,pipe⟩
  have split (x : KernelState) : descriptorFile? x tid fd =
      (((x.external.task? tid).bind fun t => x.external.fileTable? t.fileTable).bind
        fun table => table.descriptors.get? fd).bind
        fun entry => x.external.openFiles.openFiles.get? entry.openFileId := by
    simp only [descriptorFile?,Option.bind_eq_bind,Option.bind_assoc]
  rw [split,split,table]
  cases atK : k.external.task? tid with
  | none => rfl
  | some t =>
    simp only [Option.bind_some]
    cases atT : k.external.fileTable? t.fileTable with
    | none => rfl
    | some tab =>
      simp only [Option.bind_some]
      cases atE : tab.descriptors.get? fd with
      | none => rfl
      | some e => simp only [Option.bind_some,files atK atT atE]

/-- The engine's table reference, the descriptor tables, the open descriptions and the pipes
determine the rows. -/
theorem FileRows.ofTables {tid : Tid} {source : PipeId} {k u : KernelState}
    (row : (u.external.task? tid).map Task.fileTable = (k.external.task? tid).map Task.fileTable)
    (tables : u.external.fileTables = k.external.fileTables)
    (files : u.external.openFiles = k.external.openFiles)
    (pipes : u.external.pipes = k.external.pipes) : FileRows tid source k u := by
  have table : ((u.external.task? tid).bind fun t => u.external.fileTable? t.fileTable) =
      (k.external.task? tid).bind fun t => k.external.fileTable? t.fileTable := by
    cases atU : u.external.task? tid <;> cases atK : k.external.task? tid <;>
      simp only [atU,atK,Option.map_some,Option.map_none,Option.some.injEq,reduceCtorEq] at row
    · rfl
    · simp only [Option.bind_some,KernelData.fileTable?,tables,row]
  exact .ofRows table files pipes

/-- A joint step that keeps the engine's rows keeps the relation. -/
theorem FilePair.joint {run : ChildRun} {j u s : KernelState} (pair : FilePair run j s)
    (rows : FileRows run.tid run.source j u) : FilePair run u s := by
  refine ⟨fun fd mem => (rows.targets fd).trans (pair.targets fd mem),?_,?_⟩
  · intro ut st a b atU atS tabU tabS
    have old := rows.table
    rw [atU,Option.bind_some,tabU] at old
    obtain ⟨jt,atJ,tabJ⟩ := Option.bind_eq_some_iff.mp old.symm
    exact pair.slots atJ atS tabJ tabS
  · obtain ⟨p,q,jp,sq,layout,one⟩ := pair.stdin
    exact ⟨p,q,rows.pipe.trans jp,sq,layout,one⟩

/-- A standalone step that keeps the engine's rows keeps the relation. -/
theorem FilePair.solo {run : ChildRun} {j s v : KernelState} (pair : FilePair run j s)
    (rows : FileRows run.tid soloPorts.source s v) : FilePair run j v := by
  refine ⟨fun fd mem => ?_,?_,?_⟩
  · have old := pair.targets fd mem
    have same := congrArg (Option.map (Src.jointTarget run)) (rows.targets fd)
    simp only [Option.map_map] at same
    exact old.trans same.symm
  · intro jt vt a b atJ atV tabJ tabV
    have old := rows.table
    rw [atV,Option.bind_some,tabV] at old
    obtain ⟨st,atS,tabS⟩ := Option.bind_eq_some_iff.mp old.symm
    exact pair.slots atJ atS tabJ tabS
  · obtain ⟨p,q,jp,sq,layout,one⟩ := pair.stdin
    exact ⟨p,q,jp,rows.pipe.trans sq,layout,one⟩

end ProvableZdr.Gate.Proof.Extra.EngineReplay
