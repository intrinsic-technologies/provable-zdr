import ProvableZdr.Gate.Proof.Machine.ChildRead
import ProvableZdr.Gate.Proof.Machine.ChildTransfers
import ProvableZdr.Gate.Proof.ReplyCatalogBlockEntry
import ProvableZdr.Gate.Contracts.Attempt.Private

namespace ProvableZdr.Gate.Proof.ChildFds
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

/-- The pipe's scalar and vectored read paths choose the wait representation from the
remaining buffers. Both carry the descriptor's open-file ID. -/
private theorem pipe_wait (id : OpenFileId) (bs : List UserBuffer) (n : Nat) :
    PipeReadOf (match bs with
      | [b] => .pipeRead id (BitVec.ofNat 64 b.address) n
      | _ => .pipeReadv id bs n) id := by
  split
  · exact .inl ⟨_, _, rfl⟩
  · exact .inr ⟨_, _, rfl⟩

/-- The blocking branch changes only the phase of the task issuing the pipe read. -/
def PipeReadParked (k u : KernelData) (id : OpenFileId) : Prop :=
  ∃ tid t entry w, k.current = some tid ∧ k.task? tid = some t ∧
    t.phase = .syscall entry ∧ PipeReadOf w id ∧
    u = k.setTask tid {t with phase := .blocked entry w}

private def PipeBlock (id : OpenFileId) (op : SysM Outcome) : Prop :=
  ∀ {ctx last}, op.run ctx = .ok (.blocked, last) → PipeReadParked ctx.kernel last.kernel id

private theorem block_bind {id α} {op : SysM α} {next : α → SysM Outcome}
    (reads : Walk.Reads op) (tails : ∀ x, PipeBlock id (next x)) : PipeBlock id (op >>= next) := by
  intro ctx last run
  obtain ⟨x, mid, first, tail⟩ := Contracts.Attempt.run_bind_ok run
  simpa only [reads first] using tails x tail

private theorem block_impossible {id op} (never : BlockEntry.NeverBlocks op) : PipeBlock id op :=
  fun run => (never run).elim

private theorem block_if {id} (test : Prop) [Decidable test] {yes no : SysM Outcome}
    (a : PipeBlock id yes) (b : PipeBlock id no) : PipeBlock id (if test then yes else no) := by
  split <;> assumption

private theorem block_wait {id w} (pipe : PipeReadOf w id) : PipeBlock id (Syscalls.block w) := by
  intro ctx last run
  obtain ⟨_, tid, t, e, sel, row, phase, update⟩ := Contracts.Attempt.block_run_frame run
  exact ⟨tid, t, e, w, sel, row, phase, pipe, update⟩

set_option quotPrecheck false
local notation "ReadPass" => privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readPass
local notation "ReadIterator" => privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readIterator
expose_eqn LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readPass as read_pass_def
expose_eqn LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readIterator as read_iterator_def

expose_eqn LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.pipeOf as pipe_of_def
expose_eqn LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.getPipe as get_pipe_def

private theorem pipe_lookup_reads (id : PipeId) : Walk.Reads
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.pipeOf) id) := by
  rw [pipe_of_def]
  repeat' reads_step

private theorem held_pipe_reads (id : OpenFileId) : Walk.Reads
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.getPipe) id) := by
  rw [get_pipe_def]
  repeat' reads_step

private theorem read_pass (file opened id bs count first) :
    PipeBlock file (ReadPass file opened id bs count first) := by
  rw [read_pass_def]
  refine block_bind (pipe_lookup_reads id) (fun pipe => ?_)
  apply block_if
  · refine block_bind Walk.Reads.getState (fun _ => ?_)
    apply block_if
    · exact @block_impossible file _ (BlockEntry.NeverBlocks.returns _)
    · apply block_if
      · intro _ _ run
        contradiction
      · exact block_wait (pipe_wait file bs count)
  · refine @block_impossible file _ ?_
    dsimp +zetaHave only
    repeat' nonblocking_step

private theorem read_iterator (file opened id bs count) :
    PipeBlock file (ReadIterator file opened id bs count) := by
  rw [read_iterator_def]
  repeat' first
    | exact @block_impossible file _ (BlockEntry.NeverBlocks.returns _)
    | exact read_pass file opened id bs count true
    | apply block_if
    | (refine block_bind (pipe_lookup_reads _) (fun _ => ?_))
    | (refine block_bind Walk.Reads.getState (fun _ => ?_))
    | split

theorem pipe_read_parked (file opened id buffer count) {ctx last}
    (ran : (Pipe.read file opened id buffer count).run ctx = .ok (.blocked, last)) :
    PipeReadParked ctx.kernel last.kernel file :=
  read_iterator file opened id _ _ ran

theorem pipe_readv_parked (file opened id addr count) {ctx last}
    (ran : (Pipe.vector file opened id addr count false).run ctx = .ok (.blocked, last)) :
    PipeReadParked ctx.kernel last.kernel file := by
  unfold Pipe.vector at ran
  obtain ⟨imported, mid, lookup, tail⟩ := Contracts.Attempt.run_bind_ok ran
  have same := Walk.Reads.importIovecs _ _ lookup
  cases imported with
  | failed error => cases tail
  | empty => cases tail
  | imported it =>
    simpa only [same] using read_iterator file opened id it.buffers it.request tail

theorem pipe_read_reparked (file bs count) {ctx last}
    (ran : (Pipe.resumeRead file bs count).run ctx = .ok (.blocked, last)) :
    PipeReadParked ctx.kernel last.kernel file := by
  unfold Pipe.resumeRead at ran
  obtain ⟨⟨opened, id⟩, _, lookup, tail⟩ := Contracts.Attempt.run_bind_ok ran
  simpa only [held_pipe_reads file lookup] using read_pass file opened id bs count false tail

/-- The waiter retains its descriptor, and any other blocked engine task keeps its row
and its file table. The descriptor lookup is needed only for the issuing engine. -/
theorem PipeReadParked.readWaits {s : KernelState} {u file} (parked : PipeReadParked s.external u file)
    (old : BlockedReadPipe s)
    (issue : ∀ {tid t e}, s.external.current = some tid → s.external.task? tid = some t →
      t.phase = .syscall e → tid ≠ pid1 → childExecutable s tid = some 4 →
      ((Engine.syscallNumber e.context).toNat = 0 ∨ (Engine.syscallNumber e.context).toNat = 19) →
      descriptorId s tid ((Engine.syscallArguments e.context).arg1.setWidth 32).toNat = some file) :
    BlockedReadPipe {s with external := u} := by
  obtain ⟨caller, before, saved, wait, cur, was, pending, pipe, rfl⟩ := parked
  have tables (id) : (s.external.setTask caller {before with phase := .blocked saved wait}).fileTable? id =
      s.external.fileTable? id := rfl
  let after := {s with external := s.external.setTask caller {before with phase := .blocked saved wait}}
  intro tid t e w child engine row phase read
  change (s.external.setTask caller _).task? tid = some t at row
  by_cases same : caller = tid
  · subst tid
    rw [task?_setTask, ite_eq_left rfl] at row
    cases row
    cases phase
    have here : (s.external.setTask caller {before with phase := .blocked saved wait}).task? caller =
        some {before with phase := .blocked saved wait} := by simp [task?_setTask]
    have beforeExe : childExecutable s caller = some 4 := by
      exact (childExecutable_of_task (s := s) (u := after) (fun _ => rfl) here was rfl).symm.trans engine
    refine ⟨file, pipe, ?_⟩
    simpa only [descriptorId, here, was, Option.bind_some, Option.bind_eq_bind, tables] using
      issue cur was pending child beforeExe read
  · have beforeRow : s.external.task? tid = some t := by simpa only [task?_setTask, ite_eq_right same] using row
    have beforeExe : childExecutable s tid = some 4 := by
      exact (childExecutable_of_task (s := s) (u := after) (fun _ => rfl) row beforeRow rfl).symm.trans engine
    obtain ⟨id, kept, slot⟩ := old child beforeExe beforeRow phase read
    refine ⟨id, kept, ?_⟩
    simpa only [descriptorId, row, beforeRow, Option.bind_some, Option.bind_eq_bind, tables] using slot

end ProvableZdr.Gate.Proof.ChildFds
