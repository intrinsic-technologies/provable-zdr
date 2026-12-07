import ProvableZdr.Gate.Contracts.Reply.RegularWrite
import ProvableZdr.Gate.Contracts.Attempt.Private
import ProvableZdr.Gate.LinuxLemmas.Close

namespace ProvableZdr.Gate.Contracts.Reply
open Spec Spec.Gate
open LinuxUser Syscalls Syscalls.Files LinuxUserProofs

/-- Both representations of a suspended pipe writer hold the original OFD. -/
inductive PipeWriteWait (file : OpenFileId) : Wait → Prop where
  | scalar (address count written) : PipeWriteWait file (.pipeWrite file address count written)
  | vector (buffers count written) : PipeWriteWait file (.pipeWritev file buffers count written)

theorem PipeWriteWait.held {file reason} (w : PipeWriteWait file reason) :
    reason.references.head? = some file := by cases w <;> rfl

inductive PipeResult (file : OpenFileId) (k : KernelData) : Outcome → Prop where
  | returned (value) : PipeResult file k (.returns value)
  | exited : PipeResult file k .exits
  | blocked {tid task entry reason} (current : k.current = some tid) (lookup : k.task? tid = some task)
      (phase : task.phase = .blocked entry reason) (wait : PipeWriteWait file reason) : PipeResult file k .blocked

private def PipeResultOf (file : OpenFileId) (body : SysM Outcome) : Prop :=
  ∀ ctx last out, body.run ctx = .ok (out,last) → PipeResult file last.kernel out

private theorem pipe_bind {file} {α : Type} {a : SysM α} {k : α → SysM Outcome}
    (next : ∀ x, PipeResultOf file (k x)) : PipeResultOf file (a >>= k) := by
  intro ctx last out ran
  obtain ⟨x,mid,_,tail⟩ := Attempt.run_bind_ok ran
  exact next x mid last out tail

private theorem pipe_return {file} (v : BitVec 64) : PipeResultOf file (pure (.returns v)) := by
  intro ctx last out ran
  cases ran
  exact .returned v

private theorem pipe_exit (file : OpenFileId) : PipeResultOf file (pure .exits) := by
  intro ctx last out ran
  cases ran
  exact .exited

private theorem pipe_throw (file : OpenFileId) (err : Stop) : PipeResultOf file (throw err) := by
  intro ctx last out ran
  contradiction

private theorem pipe_block {file reason} (w : PipeWriteWait file reason) : PipeResultOf file (block reason) := by
  intro ctx last out ran
  obtain ⟨rfl,tid,task,entry,cur,found,phase,update⟩ := Attempt.block_run_frame ran
  rw [update]
  exact .blocked (task := {task with phase := .blocked entry reason}) cur (by simp [task?_setTask]) rfl w

set_option quotPrecheck false
local notation "WritePass" => privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.writePass
expose_eqn LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.writePass as pipe_write_pass_def

private theorem pipe_if {file : OpenFileId} (test : Prop) [Decidable test] {yes no : SysM Outcome}
    (onYes : PipeResultOf file yes) (onNo : PipeResultOf file no) :
    PipeResultOf file (if test then yes else no) := by split <;> assumption

set_option maxHeartbeats 2000000 in
private theorem write_pass_result (file opened id buffers count written first) :
    PipeResultOf file (WritePass file opened id buffers count written first) := by
  rw [pipe_write_pass_def]
  repeat' first
    | exact pipe_return _
    | exact pipe_exit _
    | exact pipe_throw _ _
    | exact pipe_block (.scalar ..)
    | exact pipe_block (.vector ..)
    | (apply pipe_block; split <;> constructor)
    | apply pipe_if
    | (apply pipe_bind; intro x; try dsimp only)
    | split

/-- A first write which blocks leaves the actual task with this OFD. -/
theorem pipe_write_result (file opened id buffer count) {ctx last out}
    (run : (Syscalls.Pipe.write file opened id buffer count).run ctx = .ok (out,last)) :
    PipeResult file last.kernel out := by
  suffices all : PipeResultOf file (Syscalls.Pipe.write file opened id buffer count) from all _ _ _ run
  unfold Syscalls.Pipe.write
  dsimp only
  apply pipe_if
  · exact pipe_return _
  · apply write_pass_result

/-- The first blocked reply has the open description selected by RDI in
its wait. Driver release and user stack growth are covered by the dispatch. -/
theorem blocked_pipe_dispatch {k table answers cpu result id} {raw : RawArguments}
    (d : Files.DescriptorContext k table) (fd : (raw.arg1.setWidth 32).toNat = d.descriptor)
    (files : k.currentFileTable? = some table) (pipe : d.openFile.target = .pipe id)
    (ran : Syscalls.execute k 1 raw answers cpu = .ok result) (blocked : result.outcome = .blocked) :
    PipeResult d.entry.openFileId result.kernel .blocked := by
  obtain ⟨value,ret⟩ | ⟨_,actual,mid,last,space,access,sameFd,sameFile,method,finalKernel⟩ :=
    write_dispatch_method d fd files ran
  · rw [blocked] at ret
    contradiction
  · have target : actual.openFile.target = .pipe id := sameFile ▸ pipe
    rw [blocked] at method
    rw [finalKernel blocked,←sameFd]
    unfold FileOperations.write at method
    split at method <;> first
      | exact pipe_write_result _ _ _ _ _ method
      | (rename_i h; rw [target] at h; contradiction)
      | contradiction

/-- Decode the retry handlers for the supplied pipe wait. `PipeResult.blocked`
identifies that wait in the task table after a write suspends. -/
theorem PipeWriteWait.handlers {file wait} (held : PipeWriteWait file wait) (tid : Tid) (t : Task)
    (entry : SyscallEntry) :
    ∃ buffers count written, waitOperations tid t entry wait =
      ⟨.asCurrent (Syscalls.Pipe.resumeWrite file buffers count written),
       some (Syscalls.Pipe.interruptWrite file written),true⟩ := by
  cases held <;> exact ⟨_,_,_,rfl⟩

local notation "GetPipe" => privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.getPipe
expose_eqn LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.getPipe as pipe_lookup_def

/-- The retry decodes the held description again, before reading or writing any data. -/
private theorem lookup_pipe_of_run {ctx last : Context} {file value}
    (ran : (GetPipe file).run ctx = .ok (value,last)) :
    ctx.kernel.openFiles.openFiles.get? file = some value.1 ∧ value.1.target = .pipe value.2 := by
  rw [pipe_lookup_def] at ran
  obtain ⟨state,mid,get,found⟩ := Attempt.run_bind_ok ran
  cases get
  cases lookup : ctx.kernel.openFiles.openFiles.get? file with
  | none => rw [lookup] at found; contradiction
  | some opened =>
    rw [lookup] at found
    cases target : opened.target <;> simp [target,OpenTarget.testPipe] at found
    all_goals first | contradiction | (cases found; exact ⟨rfl,target⟩)

/-- Both a normal pipe retry and its interrupt path select the same OFD from
the pre-retry kernel. A successful invocation establishes its physical pipe target. -/
theorem pipe_retry_target {ctx last file buffers count written out}
    (ran : (Syscalls.Pipe.resumeWrite file buffers count written).run ctx = .ok (out,last) ∨
      (Syscalls.Pipe.interruptWrite file written).run ctx = .ok (out,last)) :
    ∃ opened id, ctx.kernel.openFiles.openFiles.get? file = some opened ∧ opened.target = .pipe id := by
  cases ran with
  | inl normal =>
    unfold Syscalls.Pipe.resumeWrite at normal
    obtain ⟨value,mid,found,_⟩ := Attempt.run_bind_ok normal
    exact ⟨_,_,lookup_pipe_of_run found⟩
  | inr signal =>
    unfold Syscalls.Pipe.interruptWrite at signal
    obtain ⟨value,mid,found,_⟩ := Attempt.run_bind_ok signal
    exact ⟨_,_,lookup_pipe_of_run found⟩

end ProvableZdr.Gate.Contracts.Reply
