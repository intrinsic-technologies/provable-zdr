import ProvableZdr.Gate.Proof.Machine.Fields.ProcsRetrySocket

namespace ProvableZdr.Gate.Proof.Procs.Retry
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs Walk

namespace Keeps
variable {origin : KernelData} {tid child}

theorem getPipe (f : OpenFileId) : Keeps origin tid child
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.getPipe) f) := by
  apply read
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.getPipe))))
  repeat' reads_step

theorem pipeOf (id : PipeId) : Keeps origin tid child
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.pipeOf) id) := by
  apply read
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.pipeOf))))
  repeat' reads_step

theorem setPipe (id : PipeId) (p : LinuxUser.Pipe) : Keeps origin tid child
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.setPipe) id p) := by
  rintro c _ _ h ⟨⟩
  exact h.socketPipes _ _ h.sockets

theorem notifyReaders (id : PipeId) : Keeps origin tid child
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyReaders) id) := by
  rintro _ _ _ h ⟨⟩; exact h.epolls _

theorem notifyWriters (id : PipeId) : Keeps origin tid child
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyWriters) id) := by
  rintro _ _ _ h ⟨⟩; exact h.epolls _

theorem notifyAfterWrite (id : PipeId) (first : Bool) : Keeps origin tid child
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyAfterWrite) id first) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.notifyAfterWrite))))
  repeat' first | with_reducible apply notifyReaders | with_reducible apply notifyWriters | retry_step

theorem discarded {α : Type} {op : SysM α} (h : Keeps origin tid child op) :
    Keeps origin tid child (discard op) := by
  rw [show Functor.discard op = (op >>= fun _ => pure ()) from rfl]
  exact Files.WriteActions.KernelKeeps.seq h (fun _ => Files.WriteActions.KernelKeeps.ret _)

def readWait (f : OpenFileId) (bs : List UserBuffer) (n : Nat) : Wait :=
  match bs with
  | [b] => .pipeRead f (BitVec.ofNat 64 b.address) n
  | _ => .pipeReadv f bs n

private theorem readBlock (f : OpenFileId) (bs : List UserBuffer) (n : Nat)
    (valid : origin.taskWaitValid (readWait f bs n) = true) :
    Keeps origin tid child (block (readWait f bs n)) := by
  intro c last out st run
  apply st.block (reason := readWait f bs n) _ _ run
  · have eq := st.pipeKinds f
    have vec (xs : List UserBuffer) :
        c.kernel.taskWaitValid (.pipeReadv f xs n) = origin.taskWaitValid (.pipeReadv f xs n) :=
      congrArg (fun ok : Bool => ok && decide (n > 0) && n == (xs.map (·.length)).sum &&
        xs.all (fun b => AddressSpace.isUserRange b.address b.length)) eq
    cases bs with
    | nil => exact (vec []).trans valid
    | cons b tail =>
      cases tail with
      | nil => exact eq.trans valid
      | cons x xs => exact (vec (b::x::xs)).trans valid
  · unfold readWait; split <;> trivial

theorem readPass (f : OpenFileId) (opened : OpenFile) (id : PipeId) (bs : List UserBuffer) (n : Nat) (first : Bool)
    (valid : origin.taskWaitValid (readWait f bs n) = true) :
    Keeps origin tid child ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readPass) f opened id bs n first) := by
  -- lean-x86: the copy count is read first, the copy is `scatterWithCount`, and the count is
  -- checked against the bytes after it (`ReadChoice.ofCount`).
  have count : Keeps origin tid child readCount := by unfold readCount; repeat' retry_step
  have ofCount (a c : Nat) : Keeps origin tid child (Pipe.ReadChoice.ofCount a c) := by
    apply read; unfold Pipe.ReadChoice.ofCount; repeat' reads_step
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.readPass))))
  repeat' first
    | with_reducible apply pipeOf
    | with_reducible exact count
    | with_reducible exact discarded (scatterCount _ _ _)
    | with_reducible exact ofCount _ _
    | with_reducible apply setPipe
    | with_reducible apply notifyReaders
    | with_reducible apply notifyWriters
    | exact readBlock f bs n valid
    | retry_step

theorem resumeRead (f : OpenFileId) (bs : List UserBuffer) (n : Nat)
    (valid : origin.taskWaitValid (readWait f bs n) = true) :
    Keeps origin tid child (Pipe.resumeRead f bs n) := by
  unfold Pipe.resumeRead
  repeat' first | with_reducible apply getPipe | with_reducible apply readPass _ _ _ _ _ _ valid | retry_step

theorem interruptRead (f : OpenFileId) : Keeps origin tid child (Pipe.interruptRead f) := by
  unfold Pipe.interruptRead
  repeat' first | with_reducible apply getPipe | with_reducible apply pipeOf | retry_step

theorem interruptWrite (f : OpenFileId) (written : Nat) :
    Keeps origin tid child (Pipe.interruptWrite f written) := by
  unfold Pipe.interruptWrite
  repeat' first
    | with_reducible apply getPipe
    | with_reducible apply pipeOf
    | with_reducible apply notifyAfterWrite | retry_step
end Keeps

theorem resume_pipe_read {k : KernelData} {tid t e f addr n answers cpu r child}
    (h : HandlerState child k) (sockets : OnlyVsockSockets k) (row : k.task? tid = some t)
    (blocked : t.phase = .blocked e (.pipeRead f addr n))
    (ran : Syscalls.run k answers (resume tid) cpu = .ok r) : Facts r.kernel child := by
  apply io_of_body h sockets row blocked _ ran
  intro g body valid chosen
  cases chosen <;> rename_i eq <;> cases eq <;>
    first | apply Keeps.interruptRead | exact Keeps.resumeRead _ _ _ valid

theorem resume_pipe_readv {k : KernelData} {tid t e f bs n answers cpu r child}
    (h : HandlerState child k) (sockets : OnlyVsockSockets k) (row : k.task? tid = some t)
    (blocked : t.phase = .blocked e (.pipeReadv f bs n))
    (ran : Syscalls.run k answers (resume tid) cpu = .ok r) : Facts r.kernel child := by
  apply io_of_body h sockets row blocked _ ran
  intro g body valid chosen
  cases chosen <;> rename_i eq <;> cases eq <;> first | apply Keeps.interruptRead | apply Keeps.resumeRead
  unfold Keeps.readWait
  split <;> first | exact valid | skip
  simp only [KernelData.taskWaitValid, Bool.and_eq_true] at valid
  exact valid.1.1.1

end ProvableZdr.Gate.Proof.Procs.Retry
