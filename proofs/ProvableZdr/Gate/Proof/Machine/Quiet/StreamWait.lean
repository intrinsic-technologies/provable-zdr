import ProvableZdr.Gate.Proof.Machine.Quiet.WaitTables
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.LiveRelease

namespace ProvableZdr.Gate.Proof.Quiet.Retry.Streams
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Socket
open Files.WriteActions KernelFrame Walk Sub.HandlerWalks.Live

/-- The pipe and vsock operations can copy user memory, send a fatal SIGPIPE, and update
pipe/socket/epoll state. This relation also describes releasing the held descriptions. -/
inductive Edit : KernelData → KernelData → Prop where
  | fields {k u} : OpenRelease k u → PipeFrame k u → Edit k u
  | stores {k u} : StoreEdits k u → Edit k u
  | fatal {c last : Context} {pid status out} :
      (Exit.fatal pid status).run c = .ok (out,last) → Edit c.kernel last.kernel
  | trans {k m u} : Edit k m → Edit m u → Edit k u

theorem Edit.ttys {k u} (h : Edit k u) : u.ttys = k.ttys := by
  induction h with
  | fields frame _ => exact frame.ttys
  | stores frame => exact memory_ttys (Procs.MemoryFrame.of_stores frame)
  | @fatal c _ pid status _ ran => exact TtyExit.fatal c.kernel pid status (ctx := c) rfl ran
  | trans _ _ before after => exact after.trans before

section
variable {base : KernelData}
local notation "State" => Edit base
local notation "Keeps" => KernelKeeps (Edit base)

private theorem read {α} {op : SysM α} (r : Reads op) : Keeps op := fun h run => r run ▸ h

private theorem block (w : Wait) : Keeps (Syscalls.block w) := by
  intro c last out old ran
  obtain ⟨_,_,_,_,_,_,_,eq⟩ := Contracts.Attempt.block_run_frame ran
  rw [eq]
  exact old.trans (.fields .of_fields (PipeFrame.same))

/-- The copy primitive (lean-x86) stores into user memory only. -/
private theorem ended (address : BitVec 64) (bytes : List UInt8) (n : Nat) (full : Bool) :
    Keeps (writeUserBytesEnd address bytes n full) :=
  fun old ran => old.trans (.stores (writeEndEdits ran))

theorem signal (target : Tid) (receiver : Task) :
    Keeps (Tkill.send target receiver Signal.SIGPIPE Signal.SI_USER) := by
  intro c last out old ran
  unfold Tkill.send at ran
  obtain ⟨delivery,mid,prep,tail⟩ := run_bind_ok ran
  have saved : State mid.kernel := (io_prepare_kernel (Or.inl rfl) target receiver Signal.SI_USER c mid delivery prep).symm ▸ old
  cases delivery with
  | dropped => cases tail; exact saved
  | queued info =>
    obtain ⟨_,_,queued,done_⟩ := run_bind_ok tail
    cases queued; cases done_
    exact saved.trans (.fields .of_fields (PipeFrame.same))
  | fatal =>
    obtain ⟨t,ctx,get,called⟩ := run_bind_ok tail
    obtain ⟨rfl,_⟩ := run_getCurrentTask get
    exact saved.trans (.fatal called)

private theorem loop {α β : Type} (xs : List α) (z : β) (f : α → β → SysM (ForInStep β))
    (each : ∀ x a, Keeps (f x a)) : Keeps (forIn xs z f) := by
  induction xs generalizing z with
  | nil => exact Files.WriteActions.KernelKeeps.ret (base := State) z
  | cons x xs ih =>
    rw [List.forIn_cons]
    apply Files.WriteActions.KernelKeeps.seq (base := State) (each x z)
    rintro (_ | _) <;> first | exact Files.WriteActions.KernelKeeps.ret _ | exact ih _
private theorem range {β : Type} (r : Std.Legacy.Range) (z : β) (f : Nat → β → SysM (ForInStep β))
    (each : ∀ i a, Keeps (f i a)) : Keeps (forIn r z f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']; exact loop _ z f each

local macro "stream_walk" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact read Walk.Reads.getState
  | with_reducible exact read Walk.Reads.task
  | with_reducible exact read Walk.Reads.answer
  | with_reducible apply Files.WriteActions.KernelKeeps.ret
  | with_reducible apply Files.WriteActions.KernelKeeps.stop
  | with_reducible apply Files.WriteActions.KernelKeeps.branch
  | with_reducible refine Files.WriteActions.KernelKeeps.seq ?_ (fun _ => ?_)
  | with_reducible refine loop _ _ _ (fun _ _ => ?_)
  | with_reducible refine range _ _ _ (fun _ _ => ?_)
  | split)

theorem scatterCount (buffers : List UserBuffer) (bytes : List UInt8) (count : Nat) :
    Keeps (LinuxUser.Syscalls.Files.scatterWithCount buffers bytes count) := by
  unfold LinuxUser.Syscalls.Files.scatterWithCount
  repeat' first | with_reducible apply ended | stream_walk

private theorem socketHeld (file : OpenFileId) : Keeps
    ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.held) file) := by
  apply read
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Socket.Vsock `LinuxUser.Syscalls.Socket.Vsock.held))))
  unfold heldSocket
  repeat' reads_step
  all_goals rintro _ _ _ ⟨⟩; rfl

private theorem setVsock (id : SocketId) (st : LinuxUser.Socket.VsockState) : Keeps
    ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.setState) id st) := by
  rintro _ _ _ h ⟨⟩; exact h.trans (.fields .of_fields (PipeFrame.same))

private theorem socketWait (it : SocketTransfer) (wait : VsockWait) : Keeps
    ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.waitFor) it wait) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Socket.Vsock `LinuxUser.Syscalls.Socket.Vsock.waitFor))))
  repeat' first | with_reducible apply block | stream_walk

private theorem connect (file : OpenFileId) (intr : Bool) : Keeps (Vsock.resumeConnect file intr) := by
  unfold Vsock.resumeConnect
  repeat' first
    | with_reducible apply socketHeld
    | with_reducible apply setVsock
    | with_reducible apply block
    | stream_walk

private theorem receive (it : SocketTransfer) (resuming : Bool) : Keeps (Vsock.receive it resuming) := by
  have count : Keeps readCount := by unfold readCount; repeat' stream_walk
  unfold Vsock.receive
  repeat' first
    | with_reducible apply socketHeld
    | with_reducible apply socketWait
    | with_reducible apply setVsock
    | with_reducible exact count
    | with_reducible apply scatterCount
    | stream_walk

private theorem resumeReceive (it : SocketTransfer) (intr : Bool) :
    Keeps (Vsock.resumeTransfer it false intr) := by
  unfold Vsock.resumeTransfer
  simp only [Bool.false_eq_true, ite_false]
  repeat' first | with_reducible apply receive | with_reducible apply socketHeld | stream_walk
theorem readBuffers (buffers : List UserBuffer) (n : Nat) (fault : Option Nat) :
    Keeps (LinuxUser.Syscalls.Files.readBuffers buffers n fault) := by
  have access (a addr len) : Keeps (checkUserAccess a addr len) :=
    read fun run => Contracts.Attempt.checkUserAccess_keeps _ _ _ _ _ _ run
  unfold LinuxUser.Syscalls.Files.readBuffers
  repeat' first | with_reducible apply access | with_reducible exact read Reads.space | stream_walk

private theorem current : Keeps getCurrent := by
  apply read; unfold getCurrent; repeat' reads_step

private theorem brokenPipe (n : Nat) (flags : BitVec 32) : Keeps (Stream.brokenPipe n flags) := by
  unfold Stream.brokenPipe
  repeat' first | with_reducible apply signal | with_reducible exact current | stream_walk

private theorem send (it : SocketTransfer) : Keeps (Vsock.send it) := by
  have emit (id output) : Keeps (Network.emit id output) := by
    rintro _ _ _ h ⟨⟩; exact h
  have dropped {α : Type} {op : SysM α} (keeps : Keeps op) : Keeps (discard op) := by
    show Keeps (op >>= fun _ => pure PUnit.unit); repeat' first | exact keeps | stream_walk
  have peek (m) : Keeps (peekAnswers m) := by unfold peekAnswers; repeat' stream_walk
  have gather (bs n) : Keeps (Message.gather bs n) := by
    unfold Message.gather
    repeat' first
      | with_reducible apply readBuffers
      | with_reducible apply read (Reads.succeeds _)
      | with_reducible exact peek _
      | with_reducible apply dropped
      | stream_walk
  unfold Vsock.send
  repeat' first
    | with_reducible apply socketHeld
    | with_reducible apply brokenPipe
    | with_reducible apply read (Reads.errors _)
    | with_reducible apply gather
    | with_reducible apply emit
    | with_reducible apply setVsock
    | with_reducible apply socketWait
    | stream_walk

private theorem resumeSend (it : SocketTransfer) (intr : Bool) : Keeps (Vsock.resumeTransfer it true intr) := by
  unfold Vsock.resumeTransfer
  simp only [ite_true]
  repeat' first | with_reducible apply send | stream_walk

/-- The pipe passes (lean-x86): the reply's count, its bound, a discarded copy,
and the write pass's failure choice. -/
private theorem pipeCount : Keeps readCount := by unfold readCount; repeat' stream_walk

private theorem pipeDrop {α : Type} {op : SysM α} (keeps : Keeps op) : Keeps (discard op) := by
  show Keeps (op >>= fun _ => pure PUnit.unit); repeat' first | exact keeps | stream_walk

private theorem pipeOfCount (available n : Nat) : Keeps (LinuxUser.Syscalls.Pipe.ReadChoice.ofCount available n) := by
  unfold LinuxUser.Syscalls.Pipe.ReadChoice.ofCount; repeat' stream_walk

private theorem pipePeek (n : Nat) : Keeps (peekAnswers n) := by unfold peekAnswers; repeat' stream_walk

private theorem pipeWriteChoice (chunks : Nat) : Keeps (LinuxUser.Syscalls.Pipe.WriteChoice.read chunks) := by
  unfold LinuxUser.Syscalls.Pipe.WriteChoice.read
  repeat' first | with_reducible exact pipePeek _ | with_reducible apply pipeDrop | stream_walk

private theorem getPipe (f : OpenFileId) : Keeps
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.getPipe) f) := by
  apply read
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.getPipe))))
  repeat' reads_step

private theorem pipeOf (id : PipeId) : Keeps
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.pipeOf) id) := by
  apply read
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.pipeOf))))
  repeat' reads_step

private theorem setPipe (id : PipeId) (p : LinuxUser.Pipe) : Keeps
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.setPipe) id p) := by
  rintro _ _ _ h ⟨⟩; exact h.trans (.fields .of_fields (PipeFrame.insertPipe _ _ _))

private theorem notifyReaders (id : PipeId) : Keeps
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyReaders) id) := by
  rintro _ _ _ h ⟨⟩; exact h.trans (.fields .of_fields (PipeFrame.notifyPipeReaders _ _ _))

private theorem notifyWriters (id : PipeId) : Keeps
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyWriters) id) := by
  rintro _ _ _ h ⟨⟩; exact h.trans (.fields .of_fields (PipeFrame.notifyPipeWriters _ _ _))

private theorem notifyAfterWrite (id : PipeId) (first : Bool) : Keeps
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyAfterWrite) id first) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.notifyAfterWrite))))
  repeat' first | with_reducible apply notifyReaders | with_reducible apply notifyWriters | stream_walk

set_option maxHeartbeats 1500000 in
private theorem writePass (file : OpenFileId) (opened : OpenFile) (id : PipeId) (buffers : List UserBuffer)
    (count written : Nat) (first : Bool) : Keeps
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.writePass) file opened id buffers count written first) := by
  have discardAnswer : Keeps (discard readAnswer) := by
    rintro ⟨k, answers, events, failed, cpu⟩ _ _ st run
    cases answers <;> cases run; exact st
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.writePass))))
  repeat' first
    | with_reducible exact pipeCount
    | with_reducible apply pipeOfCount
    | with_reducible apply pipeWriteChoice
    | with_reducible apply pipeDrop
    | with_reducible apply pipeOf
    | with_reducible apply signal
    | with_reducible apply current
    | with_reducible apply notifyAfterWrite
    | with_reducible apply notifyReaders
    | with_reducible exact discardAnswer
    | with_reducible apply readBuffers
    | with_reducible apply setPipe
    | with_reducible apply block
    | stream_walk

private theorem resumeWrite (file : OpenFileId) (buffers : List UserBuffer) (count written : Nat) :
    Keeps (Pipe.resumeWrite file buffers count written) := by
  unfold Pipe.resumeWrite
  repeat' first | with_reducible apply getPipe | with_reducible apply writePass | stream_walk

private theorem pipeRead (file : OpenFileId) (bs : List UserBuffer) (n : Nat) : Keeps (Pipe.resumeRead file bs n) := by
  unfold Pipe.resumeRead
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.readPass))))
  repeat' first
    | with_reducible exact pipeCount
    | with_reducible apply pipeOfCount
    | with_reducible apply pipeDrop
    | with_reducible apply getPipe
    | with_reducible apply pipeOf
    | with_reducible apply block
    | with_reducible apply scatterCount
    | with_reducible apply setPipe
    | with_reducible apply notifyWriters
    | with_reducible apply notifyReaders
    | stream_walk

private theorem interruptRead (file : OpenFileId) : Keeps (Pipe.interruptRead file) := by
  unfold Pipe.interruptRead
  repeat' first | with_reducible apply getPipe | with_reducible apply pipeOf | stream_walk

private theorem interruptWrite (file : OpenFileId) (written : Nat) : Keeps (Pipe.interruptWrite file written) := by
  unfold Pipe.interruptWrite
  repeat' first
    | with_reducible apply getPipe | with_reducible apply pipeOf
    | with_reducible apply notifyAfterWrite | stream_walk

private theorem action {α} {op : SysM α} (kept : ∀ base, KernelKeeps (Edit base) op) : Act Edit op :=
  fun {ctx _ _} ran => kept ctx.kernel (ctx := ctx) (.fields (.refl _) (.refl _)) ran

private theorem pureResult {α} (v : α) : Act Edit (pure v) := by
  rintro _ _ _ ⟨⟩; exact .fields (.refl _) (.refl _)

theorem pipeReadFrames (tid t e f b n) : WaitFrames Edit tid t e (.pipeRead f b n) := by
  refine ⟨action (fun _ => pipeRead f _ n), ?_, pureResult⟩
  intro op h; cases h; exact action (fun _ => interruptRead f)

theorem pipeReadvFrames (tid t e f bs n) : WaitFrames Edit tid t e (.pipeReadv f bs n) := by
  refine ⟨action (fun _ => pipeRead f _ n), ?_, pureResult⟩
  intro op h; cases h; exact action (fun _ => interruptRead f)

theorem pipeWriteFrames (tid t e f b n v) : WaitFrames Edit tid t e (.pipeWrite f b n v) := by
  refine ⟨action (fun _ => resumeWrite f _ n v), ?_, pureResult⟩
  intro op h; cases h; exact action (fun _ => interruptWrite f v)

theorem pipeWritevFrames (tid t e f bs n v) : WaitFrames Edit tid t e (.pipeWritev f bs n v) := by
  refine ⟨action (fun _ => resumeWrite f _ n v), ?_, pureResult⟩
  intro op h; cases h; exact action (fun _ => interruptWrite f v)

theorem vsockFrames (tid t e w) : WaitFrames Edit tid t e (.socket (.vsock w)) := by
  cases w with
  | connect file =>
    refine ⟨action (fun _ => connect file false), ?_, pureResult⟩
    intro op h; cases h; exact action (fun _ => connect file true)
  | send it =>
    refine ⟨action (fun _ => resumeSend it false), ?_, pureResult⟩
    intro op h; cases h; exact action (fun _ => resumeSend it true)
  | receive it =>
    refine ⟨action (fun _ => resumeReceive it false), ?_, pureResult⟩
    intro op h; cases h; exact action (fun _ => resumeReceive it true)

end
end ProvableZdr.Gate.Proof.Quiet.Retry.Streams
