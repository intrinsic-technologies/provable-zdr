import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ParentBuffers
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ParentSignal

namespace ProvableZdr.Gate.Proof.Sub.ChildExecPath.ParentState
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls
variable {base : KernelData}
local notation "Acts" => ParentAction (ParentState base)

private theorem getPipe (file : OpenFileId) : Acts
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.getPipe) file) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.getPipe))))
  repeat' first | (apply ParentAction.stop; intro _ _ _ _; nofun) | parent_packet

private theorem pipeOf (id : PipeId) : Acts
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.pipeOf) id) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.pipeOf))))
  repeat' parent_packet

private theorem setPipe (id : PipeId) (p : LinuxUser.Pipe) : Acts
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.setPipe) id p) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.setPipe))))
  apply ParentAction.changed
  intro _ h
  exact h.tables

private theorem notifyReaders (id : PipeId) : Acts
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyReaders) id) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.notifyReaders))))
  apply ParentAction.changed
  intro _ h
  exact h.tables

private theorem notifyWriters (id : PipeId) : Acts
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyWriters) id) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.notifyWriters))))
  apply ParentAction.changed
  intro _ h
  exact h.tables

private theorem notifyAfterWrite (id : PipeId) (first : Bool) : Acts
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyAfterWrite) id first) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.notifyAfterWrite))))
  repeat' first | with_reducible apply notifyReaders | with_reducible apply notifyWriters | parent_packet

private theorem pipeReadPass (f : OpenFileId) (opened : OpenFile) (id : PipeId) (bs : List UserBuffer) (n : Nat) (first : Bool) : Acts
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readPass) f opened id bs n first) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.readPass))))
  repeat' first | with_reducible apply pipeOf | with_reducible apply block | with_reducible apply scatterCount
                | with_reducible apply setPipe | with_reducible apply notifyReaders | with_reducible apply notifyWriters
                | with_reducible apply ParentAction.branch
                | (with_reducible refine ParentAction.ignoredResult ?_)
                | (unfold LinuxUser.Syscalls.readCount) | (unfold LinuxUser.Syscalls.peekAnswers)
                | (unfold LinuxUser.Syscalls.Pipe.ReadChoice.ofCount)
                | (unfold LinuxUser.Syscalls.Pipe.ReadChoice.read)
                | (unfold LinuxUser.Syscalls.Pipe.WriteChoice.read)
                | (apply ParentAction.stop; intro _ _ _ _; nofun) | parent_buffer

set_option maxHeartbeats 1600000 in
private theorem pipeWritePass (f : OpenFileId) (opened : OpenFile) (id : PipeId) (bs : List UserBuffer) (n written : Nat) (first : Bool) : Acts
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.writePass) f opened id bs n written first) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.writePass))))
  repeat' first | with_reducible apply pipeOf | with_reducible apply block | with_reducible apply readBuffers
                | with_reducible apply pipeSignal | with_reducible apply setPipe | with_reducible apply notifyReaders
                | with_reducible apply notifyAfterWrite | with_reducible apply ParentAction.branch
                | (with_reducible refine ParentAction.ignoredResult ?_)
                | (unfold LinuxUser.Syscalls.readCount) | (unfold LinuxUser.Syscalls.peekAnswers)
                | (unfold LinuxUser.Syscalls.Pipe.ReadChoice.ofCount)
                | (unfold LinuxUser.Syscalls.Pipe.ReadChoice.read)
                | (unfold LinuxUser.Syscalls.Pipe.WriteChoice.read)
                | (apply ParentAction.stop; intro _ _ _ _; nofun) | parent_buffer

private theorem pipeReadIterator (f : OpenFileId) (opened : OpenFile) (id : PipeId) (bs : List UserBuffer) (n : Nat) : Acts
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readIterator) f opened id bs n) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.readIterator))))
  repeat' first | with_reducible apply pipeOf | with_reducible apply pipeReadPass | parent_buffer

theorem pipeRead (f : OpenFileId) (opened : OpenFile) (id : PipeId) (buf count : BitVec 64) : Acts (Pipe.read f opened id buf count) := by
  unfold Pipe.read
  repeat' first | with_reducible apply pipeReadIterator | parent_buffer

theorem pipeWrite (f : OpenFileId) (opened : OpenFile) (id : PipeId) (buf count : BitVec 64) : Acts (Pipe.write f opened id buf count) := by
  unfold Pipe.write
  repeat' first | with_reducible apply pipeWritePass | parent_buffer

theorem pipeResumeRead (f : OpenFileId) (bs : List UserBuffer) (n : Nat) : Acts (Pipe.resumeRead f bs n) := by
  unfold Pipe.resumeRead
  repeat' first | with_reducible apply getPipe | with_reducible apply pipeReadPass | parent_buffer

theorem pipeResumeWrite (f : OpenFileId) (bs : List UserBuffer) (n written : Nat) : Acts (Pipe.resumeWrite f bs n written) := by
  unfold Pipe.resumeWrite
  repeat' first | with_reducible apply getPipe | with_reducible apply pipeWritePass | parent_buffer

theorem pipeInterruptRead (f : OpenFileId) : Acts (Pipe.interruptRead f) := by
  unfold Pipe.interruptRead
  repeat' first | with_reducible apply getPipe | with_reducible apply pipeOf | parent_buffer

theorem pipeInterruptWrite (f : OpenFileId) (n : Nat) : Acts (Pipe.interruptWrite f n) := by
  unfold Pipe.interruptWrite
  repeat' first | with_reducible apply getPipe | with_reducible apply pipeOf | with_reducible apply notifyAfterWrite | parent_buffer

end ProvableZdr.Gate.Proof.Sub.ChildExecPath.ParentState
