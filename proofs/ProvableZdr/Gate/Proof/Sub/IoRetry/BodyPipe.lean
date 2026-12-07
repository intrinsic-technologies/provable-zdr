import ProvableZdr.Gate.Proof.Sub.IoRetry.BodySignal

/-! # Retried transfers: the pipe bodies

`Pipe.resumeRead`, `Pipe.interruptRead`, `Pipe.resumeWrite` and `Pipe.interruptWrite` from the
started kernel end in the post-state of their outcome. The walks follow
`Machine/PeerPagesResume.lean`; the outcome is tracked by `Ends`, the rows by `St`. -/

namespace ProvableZdr.Gate.Proof.Sub.IoRetry
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

namespace BodyWalk

section
variable {g : KernelData} {tid : Tid} {task : Task} {entry : SyscallEntry}

/-! ## Steps under any selection -/

section generic
variable {ph : Phase}
local notation "Keeps" => Files.WriteActions.KernelKeeps (St g tid task ph)

theorem keeps_loop {α β : Type} (xs : List α) (z : β) (f : α → β → SysM (ForInStep β))
    (each : ∀ x a, Keeps (f x a)) : Keeps (forIn xs z f) := by
  induction xs generalizing z with
  | nil => exact Files.WriteActions.KernelKeeps.ret z
  | cons x xs ih =>
    rw [List.forIn_cons]
    apply Files.WriteActions.KernelKeeps.seq (each x z)
    rintro (_ | _) <;> first | exact Files.WriteActions.KernelKeeps.ret _ | exact ih _

theorem keeps_range {β : Type} (r : Std.Legacy.Range) (z : β) (f : Nat → β → SysM (ForInStep β))
    (each : ∀ i a, Keeps (f i a)) : Keeps (forIn r z f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']; exact keeps_loop _ z f each

local macro "keeps_walk" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact keeps_read Walk.Reads.getState
  | with_reducible exact keeps_read Walk.Reads.task
  | with_reducible exact keeps_read Walk.Reads.answer
  | with_reducible apply Files.WriteActions.KernelKeeps.ret
  | with_reducible apply Files.WriteActions.KernelKeeps.stop
  | with_reducible apply Files.WriteActions.KernelKeeps.branch
  | with_reducible refine Files.WriteActions.KernelKeeps.seq ?_ (fun _ => ?_)
  | with_reducible refine keeps_loop _ _ _ (fun _ _ => ?_)
  | with_reducible refine keeps_range _ _ _ (fun _ _ => ?_)
  | split)

theorem keeps_getPipe (f : OpenFileId) : Keeps
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.getPipe) f) := by
  apply keeps_read
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.getPipe))))
  repeat' reads_step

theorem keeps_pipeOf (id : PipeId) : Keeps
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.pipeOf) id) := by
  apply keeps_read
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.pipeOf))))
  repeat' reads_step

theorem keeps_current : Keeps getCurrent := by
  apply keeps_read; unfold getCurrent; repeat' reads_step

theorem keeps_notifyAfterWrite (id : PipeId) (first : Bool) : Keeps
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyAfterWrite) id first) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.notifyAfterWrite))))
  repeat' first | with_reducible apply keeps_notifyReaders | with_reducible apply keeps_notifyWriters | keeps_walk

theorem keeps_readBuffers (buffers : List UserBuffer) (n : Nat) (fault : Option Nat) :
    Keeps (LinuxUser.Syscalls.Files.readBuffers buffers n fault) := by
  have access (a addr len) : Keeps (checkUserAccess a addr len) :=
    keeps_read fun run => Contracts.Attempt.checkUserAccess_keeps _ _ _ _ _ _ run
  unfold LinuxUser.Syscalls.Files.readBuffers
  repeat' first | with_reducible apply access | with_reducible exact keeps_read Walk.Reads.space | keeps_walk

theorem keeps_discardAnswer : Keeps (discard readAnswer) := by
  rintro ⟨k, answers, events, failed, cpu⟩ _ _ st run
  cases answers <;> cases run; exact st

/-! The counted pipe passes (lean-x86): the reply's count, its bound, a discarded
copy, and the write pass's failure choice. -/

theorem keeps_count : Keeps readCount := by unfold readCount; repeat' keeps_walk

theorem keeps_discard {α : Type} {op : SysM α} (keeps : Keeps op) : Keeps (discard op) :=
  show Keeps (op >>= fun _ => pure PUnit.unit) from
    Files.WriteActions.KernelKeeps.seq keeps (fun _ => Files.WriteActions.KernelKeeps.ret _)

theorem keeps_peek (n : Nat) : Keeps (peekAnswers n) := by unfold peekAnswers; repeat' keeps_walk

theorem keeps_ofCount (available n : Nat) : Keeps (Pipe.ReadChoice.ofCount available n) := by
  unfold Pipe.ReadChoice.ofCount; repeat' keeps_walk

theorem keeps_writeChoice (chunks : Nat) : Keeps (Pipe.WriteChoice.read chunks) := by
  unfold Pipe.WriteChoice.read
  repeat' first | with_reducible exact keeps_peek _ | with_reducible apply keeps_discard | keeps_walk

end generic

/-! ## Copies to user memory, from the running caller -/

section running
local notation "Run" => St g tid task (running tid entry)
local notation "RKeeps" => Files.WriteActions.KernelKeeps (St g tid task (running tid entry))

theorem St.current_task {k : KernelData} (h : Run k) : ∃ t, k.currentTask? = some t ∧ t.space = task.space := by
  obtain ⟨new, row, _, s, _, _, cur, _⟩ := h.self
  exact ⟨new, by simp only [KernelData.currentTask?, cur, Option.bind_some, row], s⟩

theorem St.copy {k u : KernelData} {addr bytes} (h : Run k) (ran : k.copyToUser addr bytes = some u) : Run u := by
  obtain ⟨t, ct, s⟩ := h.current_task
  have e : Edit tid task.space k u := s ▸ Edit.copy ran ct
  have same : u.tasks = k.tasks ∧ u.current = k.current ∧ Files.DeliveryReady u ∧ OnlyVsockSockets u := by
    have frame := Procs.MemoryFrame.copy ran
    cases frame
    exact ⟨rfl, rfl, ⟨h.ready.root, h.ready.init, h.ready.actions⟩, h.vsock⟩
  exact h.step e same.1 same.2.1 same.2.2.1 same.2.2.2

local macro "copy_step" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact Files.WriteActions.KernelKeeps.getState
  | with_reducible exact Files.WriteActions.KernelKeeps.answer
  | with_reducible apply Files.WriteActions.KernelKeeps.ret
  | with_reducible apply Files.WriteActions.KernelKeeps.stop
  | with_reducible apply Files.WriteActions.KernelKeeps.branch
  | with_reducible apply Files.WriteActions.KernelKeeps.access
  | with_reducible refine Files.WriteActions.KernelKeeps.seq ?_ (fun _ => ?_)
  | split)

/-- The copy primitive (lean-x86), including a partial store. -/
theorem run_end {ctx last : Context} {addr bytes n full value}
    (ran : (writeUserBytesEnd addr bytes n full).run ctx = .ok (value, last)) (held : Run ctx.kernel) :
    Run last.kernel := by
  have space : RKeeps getAddressSpace := by unfold getAddressSpace; repeat' copy_step
  have shortFault (n m) : RKeeps (checkShortCopyFault n m) := by
    unfold checkShortCopyFault; repeat' copy_step
  apply (show RKeeps (writeUserBytesEnd addr bytes n full) from ?_) held ran
  unfold writeUserBytesEnd
  repeat' first
    | (apply keeps_put; exact St.copy (by assumption) (by assumption))
    | with_reducible apply shortFault
    | with_reducible exact space
    | with_reducible apply keeps_inspect; intro c old
    | copy_step

theorem keeps_ended (address : BitVec 64) (bytes : List UInt8) (n : Nat) (full : Bool) :
    RKeeps (writeUserBytesEnd address bytes n full) :=
  fun h ran => run_end ran h

theorem keeps_scatterCount (buffers : List UserBuffer) (bytes : List UInt8) (count : Nat) :
    RKeeps (LinuxUser.Syscalls.Files.scatterWithCount buffers bytes count) := by
  unfold LinuxUser.Syscalls.Files.scatterWithCount
  repeat' first
    | with_reducible apply keeps_ended
    | (try dsimp only) <;> first
      | with_reducible exact keeps_read Walk.Reads.getState
      | with_reducible exact keeps_read Walk.Reads.task
      | with_reducible exact keeps_read Walk.Reads.answer
      | with_reducible apply Files.WriteActions.KernelKeeps.ret
      | with_reducible apply Files.WriteActions.KernelKeeps.stop
      | with_reducible apply Files.WriteActions.KernelKeeps.branch
      | with_reducible refine Files.WriteActions.KernelKeeps.seq ?_ (fun _ => ?_)
      | with_reducible refine keeps_loop _ _ _ (fun _ _ => ?_)
      | with_reducible refine keeps_range _ _ _ (fun _ _ => ?_)
      | split

end running

/-! ## The pipe bodies -/

theorem Ends.ite {ph : Phase} (c : Prop) [Decidable c] {yes no : SysM Outcome}
    (l : c → Ends g tid task entry ph yes) (r : ¬c → Ends g tid task entry ph no) :
    Ends g tid task entry ph (if c then yes else no) := by
  split
  · exact l (by assumption)
  · exact r (by assumption)

section bodies
local macro "pipe_walk" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible refine Ends.ite _ (fun _ => ?_) (fun _ => ?_)
  | with_reducible exact Ends.ret _
  | with_reducible exact Ends.exits
  | with_reducible apply Ends.stop
  | with_reducible apply Ends.block
  | with_reducible apply Ends.bindPure
  | with_reducible refine Ends.seq ?_ (fun _ => ?_)
  | with_reducible apply keeps_getPipe
  | with_reducible apply keeps_pipeOf
  | with_reducible apply keeps_setPipe
  | with_reducible apply keeps_notifyReaders
  | with_reducible apply keeps_notifyWriters
  | with_reducible apply keeps_notifyAfterWrite
  | with_reducible apply keeps_readBuffers
  | with_reducible exact keeps_discardAnswer
  | with_reducible exact keeps_count
  | with_reducible apply keeps_ofCount
  | with_reducible apply keeps_writeChoice
  | with_reducible apply keeps_discard
  | with_reducible exact keeps_current
  | with_reducible exact keeps_read Walk.Reads.getState
  | with_reducible exact keeps_read Walk.Reads.task
  | with_reducible exact keeps_read Walk.Reads.answer
  | with_reducible apply Files.WriteActions.KernelKeeps.ret
  | with_reducible apply Files.WriteActions.KernelKeeps.stop
  | with_reducible apply Files.WriteActions.KernelKeeps.branch
  | with_reducible refine Files.WriteActions.KernelKeeps.seq ?_ (fun _ => ?_)
  | with_reducible refine keeps_loop _ _ _ (fun _ _ => ?_)
  | with_reducible refine keeps_range _ _ _ (fun _ _ => ?_)
  | split
  | contradiction)

theorem ends_interruptRead (file : OpenFileId) :
    Ends g tid task entry (running tid entry) (Pipe.interruptRead file) := by
  unfold Pipe.interruptRead
  repeat' pipe_walk

theorem ends_interruptWrite (file : OpenFileId) (written : Nat) :
    Ends g tid task entry (running tid entry) (Pipe.interruptWrite file written) := by
  unfold Pipe.interruptWrite
  repeat' pipe_walk

theorem ends_resumeRead (file : OpenFileId) (bs : List UserBuffer) (n : Nat) :
    Ends g tid task entry (running tid entry) (Pipe.resumeRead file bs n) := by
  unfold Pipe.resumeRead
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.readPass))))
  repeat' first | with_reducible apply keeps_scatterCount | pipe_walk

set_option maxHeartbeats 1500000 in
theorem ends_resumeWrite (solo : ∀ id t, g.task? id = some t → t.process = task.process → id = tid)
    (file : OpenFileId) (buffers : List UserBuffer) (count written : Nat) :
    Ends g tid task entry (running tid entry) (Pipe.resumeWrite file buffers count written) := by
  unfold Pipe.resumeWrite
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.writePass))))
  repeat' first
    | with_reducible refine Ends.sigpipe solo (fun _ => ?_) (fun _ => ?_)
    | pipe_walk

set_option maxHeartbeats 1400000 in
/-- The chosen body of a pipe wait. -/
theorem ends_chosen_pipe (solo : ∀ id t, g.task? id = some t → t.process = task.process → id = tid)
    {wait : Wait} {body : SysM Outcome} (pick : Resume.ChosenBody tid task entry wait body)
    (pipe : (∃ f b n, wait = .pipeRead f b n) ∨ (∃ f bs n, wait = .pipeReadv f bs n) ∨
      (∃ f b n d, wait = .pipeWrite f b n d) ∨ (∃ f bs n d, wait = .pipeWritev f bs n d)) :
    Ends g tid task entry (running tid entry) body := by
  rcases pipe with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;>
    cases pick <;> rename_i eq <;> cases eq <;>
    first
      | exact ends_interruptRead _
      | exact ends_resumeRead _ _ _
      | exact ends_interruptWrite _ _
      | exact ends_resumeWrite solo _ _ _ _

end bodies

end
end BodyWalk
end ProvableZdr.Gate.Proof.Sub.IoRetry
