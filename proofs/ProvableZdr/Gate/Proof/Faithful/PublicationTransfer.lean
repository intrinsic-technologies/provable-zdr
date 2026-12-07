import ProvableZdr.Gate.Proof.Faithful.PublicationRows

namespace ProvableZdr.Gate.Proof.Frame.Publication
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Socket LinuxUserProofs Walk
open Files.WriteActions

private abbrev Safe (base : KernelData) {α : Type} (op : SysM α) :=
  KernelKeeps (fun k => Rows base k ∧ MaskSteps.ReadyRows k) op

private theorem withSetter {base : KernelData} {α} {op : SysM α}
    (mask : MaskSteps.Safe op) (frame : SetterFrame.Action op) : Safe base op :=
  fun h ran => ⟨h.1.setter (frame ran),mask h.2 ran⟩

private theorem readOnly {base : KernelData} {α} {op : SysM α} (read : Reads op) : Safe base op :=
  fun h ran => read ran ▸ h

private theorem listLoop {base : KernelData} {α β : Type} (xs : List α) (z : β)
    (f : α → β → SysM (ForInStep β)) (each : ∀ x a, Safe base (f x a)) : Safe base (forIn xs z f) := by
  induction xs generalizing z with
  | nil => exact KernelKeeps.ret (base := fun k => Rows base k ∧ MaskSteps.ReadyRows k) z
  | cons x xs ih =>
    rw [List.forIn_cons]
    apply KernelKeeps.seq (base := fun k => Rows base k ∧ MaskSteps.ReadyRows k) (each x z)
    rintro (_ | _) <;> first | exact KernelKeeps.ret (base := fun k => Rows base k ∧ MaskSteps.ReadyRows k) _ | exact ih _

private theorem rangeLoop {base : KernelData} {β : Type} (r : Std.Legacy.Range) (z : β)
    (f : Nat → β → SysM (ForInStep β)) (each : ∀ i a, Safe base (f i a)) : Safe base (forIn r z f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']; exact listLoop _ z f each

private theorem signal {base} (target : Tid) (receiver : Task) :
    Safe base (Tkill.send target receiver Signal.SIGPIPE Signal.SI_USER) := by
  intro c last out h ran
  refine ⟨?_,MaskSteps.Safe.signal target receiver h.2 ran⟩
  unfold Tkill.send at ran
  obtain ⟨delivery,mid,prep,tail⟩ := run_bind_ok ran
  have eq := io_prepare_kernel (Or.inl rfl) target receiver Signal.SI_USER c mid delivery prep
  have prior : Rows base mid.kernel := eq.symm ▸ h.1
  cases delivery with
  | dropped result => cases tail; exact prior
  | queued info =>
    obtain ⟨_,next,queued,done_⟩ := run_bind_ok tail
    cases done_; cases queued
    refine prior.of_views ?_ ?_
    rotate_left
    · exact fun _ p found => ⟨p,found,rfl,rfl⟩
    intro q
    rw [task?_modifyTask]
    split
    · rename_i same; subst q; simp only [Option.map_map,Function.comp_def]
    · rfl
  | fatal =>
    obtain ⟨caller,next,read,body⟩ := run_bind_ok tail
    obtain ⟨rfl,hit⟩ := run_getCurrentTask read
    exact prior.fatal (eq.symm ▸ h.2.2) hit body

private theorem sameTables {base : KernelData} {α} {op : SysM α} (mask : MaskSteps.Safe op)
    (frame : ∀ {c l value}, op.run c = .ok (value,l) →
      l.kernel.tasks = c.kernel.tasks ∧ l.kernel.processes = c.kernel.processes) : Safe base op := by
  intro c l v h ran
  obtain ⟨tasks,groups⟩ := frame ran
  exact ⟨h.1.tables tasks groups,mask h.2 ran⟩

private theorem setVsock {base} (id : SocketId) (st : LinuxUser.Socket.VsockState) :
    Safe base ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.setState) id st) := by
  apply sameTables (MaskSteps.Safe.setVsock id st)
  rintro _ _ _ ⟨⟩
  exact ⟨rfl,rfl⟩

private theorem setPipe {base} (id : PipeId) (p : LinuxUser.Pipe) :
    Safe base ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.setPipe) id p) := by
  apply sameTables (MaskSteps.Safe.setPipe id p)
  rintro _ _ _ ⟨⟩
  exact ⟨rfl,rfl⟩

private theorem notifyReaders {base} (id : PipeId) :
    Safe base ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyReaders) id) := by
  apply sameTables (MaskSteps.Safe.notifyReaders id)
  rintro _ _ _ ⟨⟩
  exact ⟨rfl,rfl⟩

local macro "pub_walk" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact KernelKeeps.getState
  | with_reducible exact KernelKeeps.task
  | with_reducible exact KernelKeeps.current
  | with_reducible exact KernelKeeps.answer
  | with_reducible apply KernelKeeps.succeeds
  | with_reducible exact readOnly (Reads.errors _)
  | with_reducible exact withSetter (MaskSteps.Safe.readBuffers _ _ _) (SetterFrame.PipeIO.gather _ _ _)
  | with_reducible exact withSetter (MaskSteps.Safe.scatterCount _ _ _) (SetterFrame.PipeIO.scatter _ _ _)
  | with_reducible exact withSetter (MaskSteps.Safe.socketHeld _) (SetterFrame.VsockCall.held _)
  | with_reducible exact withSetter (MaskSteps.Safe.getPipe _) ((privconst% ProvableZdr.Gate.Proof.ProcFrames ProvableZdr.Gate.Proof.SetterFrame.PipeIO.held) _)
  | with_reducible exact withSetter (MaskSteps.Safe.pipeOf _) ((privconst% ProvableZdr.Gate.Proof.ProcFrames ProvableZdr.Gate.Proof.SetterFrame.PipeIO.lookup) _)
  | with_reducible exact withSetter (MaskSteps.Safe.block _) (SetterFrame.blocking _)
  | with_reducible exact withSetter (MaskSteps.Safe.notifyAfterWrite _ _) ((privconst% ProvableZdr.Gate.Proof.ProcFrames ProvableZdr.Gate.Proof.SetterFrame.PipeIO.notify_after_write) _ _)
  | with_reducible apply signal
  | with_reducible apply setVsock
  | with_reducible apply setPipe
  | with_reducible apply notifyReaders
  | with_reducible apply KernelKeeps.ret
  | with_reducible apply KernelKeeps.stop
  | with_reducible apply KernelKeeps.branch
  | with_reducible refine KernelKeeps.seq ?_ (fun _ => ?_)
  | with_reducible refine listLoop _ _ _ (fun _ _ => ?_)
  | with_reducible refine rangeLoop _ _ _ (fun _ _ => ?_)
  | split)

private theorem socketWait {base} (it : SocketTransfer) (wait : VsockWait) :
    Safe base ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.waitFor) it wait) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Socket.Vsock `LinuxUser.Syscalls.Socket.Vsock.waitFor))))
  repeat' pub_walk

/-- The reply passes (lean-x86): the reply's count, its bound, a discarded copy,
the answers ahead, and the pipe write pass's failure choice. -/
private theorem pipeCount {base : KernelData} : Safe base readCount := by unfold readCount; repeat' pub_walk

private theorem pipeDrop {base : KernelData} {α : Type} {op : SysM α} (keeps : Safe base op) : Safe base (discard op) := by
  show Safe base (op >>= fun _ => pure PUnit.unit); repeat' first | exact keeps | pub_walk

private theorem pipeOfCount {base : KernelData} (available n : Nat) : Safe base (LinuxUser.Syscalls.Pipe.ReadChoice.ofCount available n) := by
  unfold LinuxUser.Syscalls.Pipe.ReadChoice.ofCount; repeat' pub_walk

private theorem pipePeek {base : KernelData} (n : Nat) : Safe base (peekAnswers n) := by unfold peekAnswers; repeat' pub_walk

private theorem pipeWriteChoice {base : KernelData} (chunks : Nat) : Safe base (LinuxUser.Syscalls.Pipe.WriteChoice.read chunks) := by
  unfold LinuxUser.Syscalls.Pipe.WriteChoice.read
  repeat' first | with_reducible exact pipePeek _ | with_reducible apply pipeDrop | pub_walk

theorem resumeReceive {base} (it : SocketTransfer) (intr : Bool) :
    Safe base (Vsock.resumeTransfer it false intr) := by
  have receive : Safe base (Vsock.receive it true) := by
    unfold Vsock.receive
    repeat' first | with_reducible apply socketWait | with_reducible exact pipeCount | pub_walk
  unfold Vsock.resumeTransfer
  simp only [Bool.false_eq_true, ite_false]
  repeat' first | with_reducible exact receive | pub_walk

theorem resumeSend {base} (it : SocketTransfer) (intr : Bool) :
    Safe base (Vsock.resumeTransfer it true intr) := by
  have broken (n flags) : Safe base (Stream.brokenPipe n flags) := by
    unfold Stream.brokenPipe
    repeat' pub_walk
  have gather (buffers n) : Safe base (Message.gather buffers n) := by
    unfold Message.gather
    repeat' first | with_reducible exact pipePeek _ | with_reducible apply pipeDrop | pub_walk
  have send : Safe base (Vsock.send it) := by
    unfold Vsock.send
    have emit (id out) : Safe base (Network.emit id out) := by rintro _ _ _ h ⟨⟩; exact h
    repeat' first | with_reducible apply broken | with_reducible apply gather
                  | with_reducible apply emit | with_reducible apply socketWait | pub_walk
  unfold Vsock.resumeTransfer
  simp only [ite_true]
  repeat' first | with_reducible exact send | pub_walk

set_option maxHeartbeats 1500000 in
theorem resumePipeWrite {base} (file : OpenFileId) (buffers : List UserBuffer) (n written : Nat) :
    Safe base (Pipe.resumeWrite file buffers n written) := by
  have discardAnswer : Safe base (discard readAnswer) := by
    rintro ⟨k,answers,ev,g,cpu⟩ _ _ h run
    cases answers <;> cases run; exact h
  have pass (opened id first) : Safe base ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.writePass)
      file opened id buffers n written first) := by
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.writePass))))
    repeat' first | with_reducible exact pipeCount | with_reducible apply pipeOfCount | with_reducible apply pipeWriteChoice | with_reducible apply pipeDrop | with_reducible exact discardAnswer | pub_walk
  unfold Pipe.resumeWrite
  repeat' first | with_reducible apply pass | pub_walk

end ProvableZdr.Gate.Proof.Frame.Publication
