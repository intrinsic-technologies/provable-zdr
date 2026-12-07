import ProvableZdr.Gate.Proof.Sub.ChildExec.PipeEvidence
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.ExecRead
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.ReleasePipes

/-!
# The pipes across the child's `execve` (`ExecPipeContents`)

On the exec edge of the gate child, with PID 1 holding a readable description of the output pipe:
the output pipe keeps a reader, the input pipe keeps its queue and the output queue stays empty.

The handler builds the new image over the caller's kernel (`ExecRead.Holds`: the pipes and the
open descriptions are the caller's, and the descriptor tables are the caller's with one new
table) and then releases the caller's old resources (`release_pipes`):

* PID 1's table is not the child's old table (`ChildOwnTable`) and not the new one (a new
  identity), so the description PID 1 reads the output pipe through stays;
* the child's descriptor 0 survives the exec (it is not close-on-exec at setup 3), so a
  description of the input pipe is left and the pipe is as it was;
* a pipe is as it was or it is gone, so the output queue stays empty.

The completion of the call (the return to the new image and signal delivery) keeps the open
descriptions and the pipes.
-/

namespace ProvableZdr.Gate.Proof.Sub.ExecIsolation
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Syscalls LinuxUserProofs
open Extra.ChildTrack

/-- The queue of a pipe that is the same row in two kernels. -/
theorem pipeBytes_same {s u : KernelState} {pipe : PipeId}
    (same : u.external.pipes.get? pipe = s.external.pipes.get? pipe) :
    Llama2c.pipeBytes u pipe = Llama2c.pipeBytes s pipe := by
  unfold Llama2c.pipeBytes KernelData.pipe?
  rw [same]

/-- A pipe that is gone has no bytes. -/
theorem pipeBytes_gone {u : KernelState} {pipe : PipeId}
    (gone : u.external.pipes.get? pipe = none) : Llama2c.pipeBytes u pipe = [] := by
  unfold Llama2c.pipeBytes KernelData.pipe?
  rw [gone]
  rfl

open scoped LinuxUserProofs.VM.FileTableOrder in
set_option maxHeartbeats 800000 in
/-- The exec edge keeps the reader PID 1 holds and both queues. -/
theorem exec_pipe_contents : Sub.ChildExec.Pipes.ExecPipeContents := by
  intro h s w answers u es pre fork tail tid p req inv mi split birth walk hit step reads before
  obtain ⟨_, _, filled, empty⟩ := before
  -- the call and its handler
  obtain ⟨ref, _, _, child, _⟩ := pending_at_exec mi hit
  obtain ⟨_, found, _⟩ := pendingSyscall_lookup ref
  obtain ⟨call, r, ip, sp, pending, nr, run, out, done_⟩ :=
    KernelFrame.executed_handler mi step hit found
  obtain ⟨_, found, _⟩ := pendingSyscall_lookup call
  obtain ⟨v, ⟨kPipes, kOpen, kTables⟩, same, holds⟩ := exec_read mi call nr run out
    (S := fun k => k.pipes = s.external.pipes ∧ k.openFiles = s.external.openFiles ∧
      k.fileTables = s.external.fileTables)
    ⟨rfl, rfl, rfl⟩ (fun held _ _ => by unfold StackGrowth.grow; split <;> exact held)
  have bPipes : v.built.pipes = s.external.pipes := holds.builtPipes.trans (holds.midPipes.trans kPipes)
  have bOpen : v.built.openFiles = s.external.openFiles :=
    holds.builtOpen.trans (holds.midOpen.trans kOpen)
  have mTables : v.mid.fileTables = s.external.fileTables := holds.midTables.trans kTables
  -- the completion keeps the descriptions and the pipes
  have result := KernelFrame.childExecveFilesFilters mi call nr run
  have after := KernelFrame.completion result.1.1.ready result.2 done_
  have opened : u.external.openFiles = r.kernel.openFiles := after.rows.opened
  have pipes := congrArg KernelData.pipes (after.stored result.1.1.rseq).fields
  change u.external.pipes = r.kernel.pipes at pipes
  -- PID 1's description of the output pipe
  obtain ⟨n, file, readsFile, target, readable⟩ := reads
  unfold LinuxUserPrelude.descriptorFile? at readsFile
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at readsFile
  obtain ⟨init, initFound, ptable, ptab, entry, slot, fileAt⟩ := readsFile
  have builtRow : v.built.fileTable? init.fileTable = some ptable := by
    obtain ⟨made, tables⟩ := holds.builtTables
    have below := Execs.table_below_fold v.mid init.fileTable ptable
      (by simpa only [KernelData.fileTable?, mTables] using ptab)
    have fresh := holds.freshTable
    have apart : compare v.fresh.fileTable init.fileTable ≠ .eq := by
      intro eq
      have := congrArg FileTableId.val (Std.LawfulEqCmp.eq_of_compare eq)
      omega
    have := ptab
    simp only [KernelData.fileTable?, tables, mTables, Std.TreeMap.get?_eq_getElem?,
      Std.TreeMap.getElem?_insert] at this ⊢
    rw [ite_eq_right apart]
    exact this
  have other : init.fileTable ≠ (Rseq.scheduleRefresh v.task).fileTable := by
    rw [same]
    exact fun eq => mi.childFds.own tid call.task init child found initFound eq.symm
  have kept := release_pipes holds.free holds.sockets builtRow other holds.released
  -- the child's descriptor 0 after the exec
  have saved := (privconst% ProvableZdr.Gate.Proof.Machine.ExtraDefs
    ProvableZdr.Gate.Proof.Extra.resume_of_pending) call
  obtain ⟨setup, _, _, input, _⟩ := walk.last.2 _ saved
  obtain ⟨task, tab, inId, outId, _, _, _, _, foundTask, table, _, _, _, _, _, _, _, _, _, fd0, _⟩ :=
    setup
  have zero := fd0 (by decide)
  change descriptorFile? s tid 0 = _ at input
  simp only [descriptorFile?, foundTask, table, zero, Option.bind_eq_bind, Option.bind_some]
    at input
  have stdin := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildExecChannels
    ProvableZdr.Gate.Proof.Extra.ChildTrack.pipe_slots_at_exec) mi step hit foundTask table zero input
  unfold LinuxUserPrelude.descriptorFile? at stdin
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at stdin
  obtain ⟨_, _, _, _, inEntry, _, inFile⟩ := stdin
  rw [opened] at inFile
  refine ⟨?_, ?_, ?_⟩
  · have left := kept.held slot (by rw [bOpen]; exact fileAt) target
    exact ExecPipes.reader_of_openFile (state := u) (by rw [opened]; exact left) target readable
  · have row := kept.live inFile (pipe := p.input) rfl
    rw [pipeBytes_same (s := s) (by rw [pipes, row, bPipes])]
    exact filled
  · rcases kept.queues p.output with row | gone
    · rw [pipeBytes_same (s := s) (by rw [pipes, row, bPipes])]
      exact empty
    · exact pipeBytes_gone (by rw [pipes]; exact gone)

open scoped LinuxUserProofs.VM.FileTableOrder in
set_option maxHeartbeats 800000 in
/-- The exec edge keeps the input queue and leaves the output queue as it was or gone, with no
premise on PID 1: the release of the old resources is seen from the child's new descriptor table,
whose identifier is above every existing one. -/
theorem exec_pipe_queues {s u : KernelState} {answers : List Syscalls.Answer} {es : List Event}
    {tid : Tid} {p : AttemptChannels} (mi : MachineInv s) (held : Holds rules tid p (.setup 3) s)
    (hit : executed ⟨s, .reply answers, u, es⟩ tid = true)
    (step : Engine.step P s (.reply answers) = .next u es) :
    Llama2c.pipeBytes u p.input = Llama2c.pipeBytes s p.input ∧
      (Llama2c.pipeBytes u p.output = Llama2c.pipeBytes s p.output ∨
        Llama2c.pipeBytes u p.output = []) := by
  obtain ⟨ref, _, _, _, _⟩ := pending_at_exec mi hit
  obtain ⟨_, found, _⟩ := pendingSyscall_lookup ref
  obtain ⟨call, r, ip, sp, pending, nr, run, out, done_⟩ :=
    KernelFrame.executed_handler mi step hit found
  obtain ⟨_, found, _⟩ := pendingSyscall_lookup call
  obtain ⟨v, ⟨kPipes, kOpen, kTables⟩, same, holds⟩ := exec_read mi call nr run out
    (S := fun k => k.pipes = s.external.pipes ∧ k.openFiles = s.external.openFiles ∧
      k.fileTables = s.external.fileTables)
    ⟨rfl, rfl, rfl⟩ (fun held _ _ => by unfold StackGrowth.grow; split <;> exact held)
  have bPipes : v.built.pipes = s.external.pipes := holds.builtPipes.trans (holds.midPipes.trans kPipes)
  have mTables : v.mid.fileTables = s.external.fileTables := holds.midTables.trans kTables
  -- the completion keeps the descriptions and the pipes
  have result := KernelFrame.childExecveFilesFilters mi call nr run
  have after := KernelFrame.completion result.1.1.ready result.2 done_
  have opened : u.external.openFiles = r.kernel.openFiles := after.rows.opened
  have pipes := congrArg KernelData.pipes (after.stored result.1.1.rseq).fields
  change u.external.pipes = r.kernel.pipes at pipes
  -- the child's descriptor 0 before the exec
  have saved := (privconst% ProvableZdr.Gate.Proof.Machine.ExtraDefs
    ProvableZdr.Gate.Proof.Extra.resume_of_pending) call
  obtain ⟨setup, _, _, input, _⟩ := held.2 _ saved
  obtain ⟨task, tab, inId, outId, _, _, _, _, foundTask, table, _, _, _, _, _, _, _, _, _, fd0, _⟩ :=
    setup
  -- the new table, from which the release is seen
  obtain ⟨made, tables⟩ := holds.builtTables
  have freshRow : v.built.fileTable? v.fresh.fileTable = some made := by
    simp only [KernelData.fileTable?, tables, Std.TreeMap.get?_eq_getElem?,
      Std.TreeMap.getElem?_insert_self]
  have other : v.fresh.fileTable ≠ (Rseq.scheduleRefresh v.task).fileTable := by
    rw [same]
    cases Option.some.inj (found.symm.trans foundTask)
    intro eq'
    have eq : v.fresh.fileTable = call.task.fileTable := eq'
    have below := Execs.table_below_fold v.mid call.task.fileTable tab
      (by simpa only [KernelData.fileTable?, mTables] using table)
    have fresh := holds.freshTable
    rw [← eq, fresh] at below
    omega
  have kept := release_pipes holds.free holds.sockets freshRow other holds.released
  -- the child's descriptor 0 after the exec
  have zero := fd0 (by decide)
  change descriptorFile? s tid 0 = _ at input
  simp only [descriptorFile?, foundTask, table, zero, Option.bind_eq_bind, Option.bind_some]
    at input
  have stdin := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildExecChannels
    ProvableZdr.Gate.Proof.Extra.ChildTrack.pipe_slots_at_exec) mi step hit foundTask table zero input
  unfold LinuxUserPrelude.descriptorFile? at stdin
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at stdin
  obtain ⟨_, _, _, _, inEntry, _, inFile⟩ := stdin
  rw [opened] at inFile
  refine ⟨?_, ?_⟩
  · have row := kept.live inFile (pipe := p.input) rfl
    exact pipeBytes_same (by rw [pipes, row, bPipes])
  · rcases kept.queues p.output with row | gone
    · exact .inl (pipeBytes_same (by rw [pipes, row, bPipes]))
    · exact .inr (pipeBytes_gone (by rw [pipes]; exact gone))

end ProvableZdr.Gate.Proof.Sub.ExecIsolation
