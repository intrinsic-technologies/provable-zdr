import ProvableZdr.Gate.Proof.Machine.Extra.Pid1Retry
import ProvableZdr.Gate.Proof.Machine.Extra.ScalarPipeWait

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls Walk
open Pid1Retry
open scoped Pid1Retry

namespace PipeRetry
private def Edits (files : OpenFileTable → Prop) :=
  ∀ (table : OpenFileTable) (edit : Epoll.State → Epoll.State), files table → files (table.mapEpolls edit)

section
variable {files : OpenFileTable → Prop}
local notation "Frames" => Pid1Retry.Keeps files

private theorem currentRead : Reads getCurrent := by unfold getCurrent; repeat' reads_step
private theorem readBuffers (bs n fault) : Frames (LinuxUser.Syscalls.Files.readBuffers bs n fault) := by
  have access (a addr len) : Frames (checkUserAccess a addr len) :=
    Pid1Retry.read fun run => Contracts.Attempt.checkUserAccess_keeps _ _ _ _ _ _ run
  unfold LinuxUser.Syscalls.Files.readBuffers
  repeat' first | with_reducible exact Pid1Retry.read Reads.space | with_reducible apply access | retry_caller

private theorem getPipe (f : OpenFileId) : Frames
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.getPipe) f) := by
  apply Pid1Retry.read
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.getPipe))))
  repeat' reads_step

private theorem pipeOf (id : PipeId) : Frames
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.pipeOf) id) := by
  apply Pid1Retry.read
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.pipeOf))))
  repeat' reads_step

private theorem setPipe (id : PipeId) (p : LinuxUser.Pipe) : Frames
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.setPipe) id p) := by
  rintro _ _ _ h ⟨⟩; exact tables h

private theorem notifyReaders (stable : Edits files) (id : PipeId) : Frames
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyReaders) id) := by
  rintro _ _ _ h ⟨⟩; exact ⟨stable _ _ h.opened,h.global,h.selected,h.task⟩

private theorem notifyWriters (stable : Edits files) (id : PipeId) : Frames
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyWriters) id) := by
  rintro _ _ _ h ⟨⟩; exact ⟨stable _ _ h.opened,h.global,h.selected,h.task⟩

private theorem notifyAfterWrite (stable : Edits files) (id : PipeId) (first : Bool) : Frames
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyAfterWrite) id first) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.notifyAfterWrite))))
  repeat' first | with_reducible apply notifyReaders stable | with_reducible apply notifyWriters stable | retry_caller

set_option maxHeartbeats 1500000 in
private theorem writePass (stable : Edits files) (file : OpenFileId) (opened : OpenFile) (id : PipeId) (buffers : List UserBuffer)
    (count written : Nat) (first : Bool) : Reports files
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.writePass) file opened id buffers count written first) := by
  have discardAnswer : Frames (discard readAnswer) := by
    rintro ⟨k, answers, events, failed, cpu⟩ _ _ st run
    cases answers <;> cases run; exact st
  have choice (n) : Frames (Pipe.WriteChoice.read n) := by
    unfold Pipe.WriteChoice.read peekAnswers
    repeat' first | with_reducible exact discardAnswer | retry_caller
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.writePass))))
  repeat' first
    | with_reducible apply pipeOf
    | with_reducible apply choice
    | with_reducible apply signal
    | with_reducible exact Pid1Retry.read currentRead
    | with_reducible apply notifyAfterWrite stable
    | with_reducible apply notifyReaders stable
    | with_reducible exact discardAnswer
    | with_reducible apply readBuffers
    | with_reducible apply setPipe
    | retry_caller

private theorem resumeWrite (stable : Edits files) (file : OpenFileId) (buffers : List UserBuffer) (count written : Nat) :
    Reports files (Pipe.resumeWrite file buffers count written) := by
  unfold Pipe.resumeWrite
  repeat' first | with_reducible apply getPipe | with_reducible apply writePass stable | retry_caller


private theorem interrupt (stable : Edits files) (file : OpenFileId) (written : Nat) :
    Reports files (Pipe.interruptWrite file written) := by
  apply Reports.kept
  unfold Pipe.interruptWrite
  repeat' first | with_reducible apply getPipe | with_reducible apply pipeOf
                | with_reducible apply notifyAfterWrite stable | retry_caller

end
end PipeRetry

/-- The two possible encodings of a pending pipe write on this open file. -/
inductive PipeWriteOn (file : OpenFileId) : Wait → Prop
  | scalar (addr count written) : PipeWriteOn file (.pipeWrite file addr count written)
  | vector (buffers count written) : PipeWriteOn file (.pipeWritev file buffers count written)

namespace PipeRetry

private theorem install (file : OpenFileId) (bs : List UserBuffer) (n written : Nat) :
    WaitInstalled (PipeWriteOn file) (Pipe.resumeWrite file bs n written) := by
  unfold Pipe.resumeWrite
  apply WaitInstalled.bind
  rintro ⟨opened,id⟩
  dsimp only
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.writePass))))
  repeat' (try dsimp only) <;> first
    | with_reducible apply WaitInstalled.block
    | with_reducible apply PipeWriteOn.scalar
    | with_reducible apply PipeWriteOn.vector
    | with_reducible apply WaitInstalled.impossible (BlockEntry.NeverBlocks.returns _)
    | with_reducible apply WaitInstalled.impossible (BlockEntry.NeverBlocks.throws _)
    | with_reducible refine WaitInstalled.ite _ _ _ (fun _ => ?_) (fun _ => ?_)
    | with_reducible refine WaitInstalled.bind (fun _ => ?_)
    | split
  all_goals first | rintro _ _ ⟨⟩ | (split <;> constructor)

private theorem interruptNever (file written) : BlockEntry.NeverBlocks (Pipe.interruptWrite file written) := by
  unfold Pipe.interruptWrite
  repeat' nonblocking_step

end PipeRetry

/-- The scalar and vectored pipe write retries may reduce the buffer list. A reblocked
write still holds the same file. Any file-table predicate preserved by epoll notifications
survives the retry, including the lookup of the pipe description itself. -/
theorem retryTrace_pipe_write_rows {g m : KernelData} {t e old new saved wait file}
    {files : OpenFileTable → Prop}
    (stable : ∀ table edit, files table → files (table.mapEpolls edit)) (initialFiles : files g.openFiles)
    (global : g.hostFacts.nestedPidNamespace = .known false) (init : t.process = .namespaceInit)
    (kind : PipeWriteOn file old) (trace : Resume.RetryTrace g m pid1 t e old)
    (found : m.task? pid1 = some new) (blocked : new.phase = .blocked saved wait) :
    PipeWriteOn file wait ∧ files m.openFiles := by
  apply Pid1Retry.trace (by cases kind <;> trivial) initialFiles global init _ _ trace found blocked
  · intro body chosen
    cases kind <;> cases chosen with
    | interrupt eq =>
      cases eq
      exact ⟨PipeRetry.interrupt stable _ _, WaitInstalled.impossible (PipeRetry.interruptNever _ _)⟩
    | retry eq =>
      cases eq
      exact ⟨PipeRetry.resumeWrite stable _ _ _ _, PipeRetry.install _ _ _ _⟩
    | signal eq => cases eq
  · intro w form
    cases kind <;> cases form <;> rfl

theorem retryTrace_pipe_write_file {g m : KernelData} {t e old new saved wait file}
    (global : g.hostFacts.nestedPidNamespace = .known false) (init : t.process = .namespaceInit)
    (kind : PipeWriteOn file old) (trace : Resume.RetryTrace g m pid1 t e old)
    (found : m.task? pid1 = some new) (blocked : new.phase = .blocked saved wait) : PipeWriteOn file wait :=
  (retryTrace_pipe_write_rows (files := fun _ => True) (fun _ _ h => h) trivial global init kind trace found blocked).1

end ProvableZdr.Gate.Proof.Extra.KernelStop
