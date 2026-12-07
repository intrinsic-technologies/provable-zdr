import ProvableZdr.Gate.Proof.Files.RefEngine
import ProvableZdr.Gate.Proof.Machine.KernelFrame.StackRetries
import ProvableZdr.Gate.Proof.Machine.ChildResume
import ProvableZdr.Gate.Contracts.Sink.WaitMemory
import ProvableZdr.Gate.Contracts.Sink.Sleep

/-! # File references across a gate retry

The machine invariant restricts blocked waits to pipes, vsocks, wait4, pause and sleep.
Walk those bodies with `RefWalk.Action`, then follow the selected body, the task update
and the retained-description release in `Resume.RetryTrace`. -/

namespace ProvableZdr.Gate.Proof.Files.Ref.Retry
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls RefWalk
open LinuxUser.Syscalls.Socket

set_option quotPrecheck false

private theorem read {α : Type} {op : SysM α} (h : Walk.Reads op) : Action op :=
  fun ran => h ran ▸ RefKept.refl _

private theorem block (w : Wait) : Action (Syscalls.block w) := fun ran => (Yields.block w ran).1

private theorem range {β : Type} (r : Std.Legacy.Range) (z : β) (f : Nat → β → SysM (ForInStep β))
    (each : ∀ i a, Action (f i a)) : Action (forIn r z f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact Action.forIn_list _ _ _ each

local macro "retry_action" : tactic => `(tactic| (try dsimp only) <;> first
  | peel_jp
  | use_jp
  | with_reducible exact Action.task
  | with_reducible exact Action.current
  | with_reducible exact Action.getContext
  | with_reducible exact Action.answer
  | with_reducible apply Action.ret
  | with_reducible apply Action.stop
  | with_reducible apply Action.branch
  | with_reducible refine Action.bind ?_ (fun _ => ?_)
  | with_reducible refine Action.forIn_list _ _ _ (fun _ _ => ?_)
  | with_reducible refine range _ _ _ (fun _ _ => ?_)
  | split)

private theorem Action.readBuffers (bs : List UserBuffer) (count : Nat) (fault : Option Nat := none) :
    Action (Files.readBuffers bs count fault) := by
  unfold Files.readBuffers
  try dsimp +zetaHave only
  refine Action.bind (Action.forIn_list bs _ _ fun b st => ?_) fun _ => by repeat' retry_action
  try dsimp +zetaHave only
  repeat' first | with_reducible apply Action.access | with_reducible exact Action.space | retry_action

/-- `scatterWithCount` takes the copy count and stores each buffer with `writeUserBytesEnd`
(lean-x86). -/
private theorem Action.scatterWithCount (bs : List UserBuffer) (bytes : List UInt8) (count : Nat) :
    Action (Files.scatterWithCount bs bytes count) := by
  unfold Files.scatterWithCount
  try dsimp +zetaHave only
  refine Action.bind (Action.forIn_list bs _ _ fun b st => ?_) fun _ => by repeat' retry_action
  try dsimp +zetaHave only
  repeat' first | with_reducible apply Action.writeEnd | retry_action

private theorem Action.discarded {α : Type} {op : SysM α} (h : Action op) : Action (discard op) :=
  Action.mapConst () h

private theorem Action.readCountR : Action LinuxUser.Syscalls.readCount := by
  apply read; unfold LinuxUser.Syscalls.readCount; repeat' reads_step

private theorem Action.peekAnswersR (n : Nat) : Action (LinuxUser.Syscalls.peekAnswers n) := by
  apply read; unfold LinuxUser.Syscalls.peekAnswers; repeat' reads_step

/-- The signal-queue allocation is an answer choice (lean-x86). -/
private theorem Action.queueAllocationR : Action SendSignal.QueueAllocation.read := by
  unfold SendSignal.QueueAllocation.read
  repeat' first | with_reducible apply Action.succeeds | retry_action

/-! ## `SendSignal` & `Tkill` -/

private theorem Action.sendSignalPrepare (target : Tid) (recv : Task) (sig : Nat) (code : BitVec 32) :
    Action (SendSignal.prepare target recv sig code) := by
  have hdisc : Action (SendSignal.discardInitStop recv.process sig) := by
    apply From.action; intro k
    unfold SendSignal.discardInitStop
    try dsimp +zetaHave only
    split
    · exact From.of_action (Action.ret _)
    · apply From.getContext; intro ctx saved
      try dsimp +zetaHave only
      split
      · exact From.of_action (Action.ret _)
      · refine From.seq ?_ (fun _ => From.of_action (Action.ret _))
        apply From.set
        have hmp := RefKept.modifyProcess ctx.kernel recv.process
          (fun p => { p with sharedPending := p.sharedPending.filter fun i => i.number != Signal.SIGCONT })
          (fun _ => rfl)
        exact (saved.trans hmp).trans RefKept.of_fields
  have hact (p) : Action (SendSignal.action p sig) := by unfold SendSignal.action; repeat' retry_action
  have hign (k pid blk act) : Action (SendSignal.ignored k pid blk act sig) := by
    unfold SendSignal.ignored
    repeat' first | with_reducible apply Action.require | retry_action
  have hq (s sp t u) : Action (SendSignal.queueEntry s sp t u sig code) := by
    unfold SendSignal.queueEntry
    repeat' first
      | with_reducible exact Action.queueAllocationR
      | with_reducible apply Action.succeeds
      | retry_action
  unfold SendSignal.prepare
  repeat' first
    | with_reducible exact Action.task
    | with_reducible exact Action.process
    | with_reducible exact hdisc
    | with_reducible apply hact
    | with_reducible apply hign
    | with_reducible apply hq
    | retry_action

private theorem Action.sendSignalQueue (target : Tid) (info : Signal.Info) :
    Action (SendSignal.queue target info) :=
  Action.modifyKernel _ (fun _ => RefKept.of_fields)

private theorem Yields.tkillSend (target : Tid) (recv : Task) (sig : Nat) (code : BitVec 32 := Signal.SI_TKILL) :
    Yields (Tkill.send target recv sig code) := by
  unfold Tkill.send SendSignal.killCaller
  refine Yields.bind (Action.sendSignalPrepare target recv sig code) fun del => ?_
  cases del with
  | dropped res => exact Yields.ret res
  | fatal => refine Yields.bind Action.task fun t => Yields.exitFatal t.process _
  | queued info => refine Yields.bind (Action.sendSignalQueue target info) fun _ => Yields.ret 0

private theorem socketHeld (file : OpenFileId) : Action
    ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.held) file) := by
  apply read
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Socket.Vsock `LinuxUser.Syscalls.Socket.Vsock.held))))
  unfold heldSocket
  repeat' reads_step
  all_goals rintro _ _ _ ⟨⟩; rfl

private theorem setVsock (id : SocketId) (st : LinuxUser.Socket.VsockState) : Action
    ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.setState) id st) := by
  intro c last v ran
  have sk := fun vs => Files.PreservesProtocols.setState id st vs ran
  cases ran; exact RefKept.of_vsock sk

private theorem socketWait (it : SocketTransfer) (wait : VsockWait) : Action
    ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.waitFor) it wait) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Socket.Vsock `LinuxUser.Syscalls.Socket.Vsock.waitFor))))
  repeat' first | with_reducible apply block | retry_action

private theorem connect (file : OpenFileId) (intr : Bool) : Action (Vsock.resumeConnect file intr) := by
  unfold Vsock.resumeConnect
  repeat' first
    | with_reducible apply socketHeld
    | with_reducible apply setVsock
    | with_reducible apply block
    | retry_action

private theorem receive (it : SocketTransfer) (resuming : Bool) : Action (Vsock.receive it resuming) := by
  unfold Vsock.receive
  repeat' first
    | with_reducible apply socketHeld
    | with_reducible apply socketWait
    | with_reducible apply setVsock
    | with_reducible exact Action.readCountR
    | with_reducible apply Action.scatterWithCount
    | retry_action

private theorem resumeReceive (it : SocketTransfer) (intr : Bool) :
    Action (Vsock.resumeTransfer it false intr) := by
  unfold Vsock.resumeTransfer
  simp only [Bool.false_eq_true, ite_false]
  repeat' first | with_reducible apply receive | with_reducible apply socketHeld | retry_action

private theorem signal (id : Tid) (t : Task) : Action (Tkill.send id t Signal.SIGPIPE Signal.SI_USER) :=
  fun ran => (Yields.tkillSend id t _ _ ran).1

private theorem brokenPipe (n : Nat) (flags : BitVec 32) : Action (Stream.brokenPipe n flags) := by
  unfold Stream.brokenPipe
  repeat' first | with_reducible apply signal | with_reducible exact Action.current | retry_action

/-- `Vsock.send` (lean-x86): no resume flag, outputs through `Network.emit`. -/
private theorem send (it : SocketTransfer) : Action (Vsock.send it) := by
  have emit (id output) : Action (Socket.Network.emit id output) := by
    unfold Socket.Network.emit; rintro _ _ _ ⟨⟩; exact RefKept.refl _
  have gather (bs n) : Action (Message.gather bs n) := by
    unfold Message.gather
    repeat' first
      | with_reducible apply Action.discarded
      | with_reducible apply Action.peekAnswersR
      | with_reducible apply Action.readBuffers
      | with_reducible apply Action.succeeds
      | retry_action
  unfold Vsock.send
  repeat' first
    | with_reducible apply socketHeld
    | with_reducible apply brokenPipe
    | with_reducible apply Action.errors
    | with_reducible apply gather
    | with_reducible apply emit
    | with_reducible apply setVsock
    | with_reducible apply socketWait
    | retry_action

private theorem resumeSend (it : SocketTransfer) (intr : Bool) : Action (Vsock.resumeTransfer it true intr) := by
  unfold Vsock.resumeTransfer
  simp only [ite_true]
  repeat' first | with_reducible apply send | retry_action

private theorem getPipe (f : OpenFileId) : Action
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.getPipe) f) := by
  apply read
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.getPipe))))
  repeat' reads_step

private theorem pipeOf (id : PipeId) : Action
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.pipeOf) id) := by
  apply read
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.pipeOf))))
  repeat' reads_step

private theorem setPipe (id : PipeId) (p : LinuxUser.Pipe) : Action
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.setPipe) id p) := by
  rintro _ _ _ ⟨⟩; exact RefKept.of_fields

private theorem notifyReaders (id : PipeId) : Action
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyReaders) id) := by
  rintro c _ _ ⟨⟩; exact (RefKept.notifyPipe c.kernel _ _).1

private theorem notifyWriters (id : PipeId) : Action
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyWriters) id) := by
  rintro c _ _ ⟨⟩; exact (RefKept.notifyPipe c.kernel _ _).2

private theorem notifyAfterWrite (id : PipeId) (first : Bool) : Action
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyAfterWrite) id first) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.notifyAfterWrite))))
  repeat' first | with_reducible apply notifyReaders | with_reducible apply notifyWriters | retry_action

set_option maxHeartbeats 1500000 in
private theorem writePass (file : OpenFileId) (opened : OpenFile) (id : PipeId) (buffers : List UserBuffer)
    (count written : Nat) (first : Bool) : Action
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.writePass) file opened id buffers count written first) := by
  have discardAnswer : Action (discard readAnswer) := by
    rintro ⟨k, answers, events, failed, cpu⟩ _ _ run
    cases answers <;> cases run; exact RefKept.refl _
  have writeChoice (n : Nat) : Action (Pipe.WriteChoice.read n) := by
    have peek (m : Nat) : Walk.Reads (LinuxUser.Syscalls.peekAnswers m) := by
      unfold LinuxUser.Syscalls.peekAnswers; repeat' reads_step
    have drop : Walk.Reads (discard readAnswer) := Walk.Reads.discard Walk.Reads.answer
    apply read; unfold Pipe.WriteChoice.read
    repeat' first | with_reducible exact peek _ | with_reducible exact drop | reads_step
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.writePass))))
  repeat' first
    | with_reducible apply pipeOf
    | with_reducible apply signal
    | with_reducible exact Action.current
    | with_reducible apply notifyAfterWrite
    | with_reducible apply notifyReaders
    | with_reducible exact discardAnswer
    | with_reducible apply writeChoice
    | with_reducible apply Action.readBuffers
    | with_reducible apply setPipe
    | with_reducible apply block
    | retry_action

private theorem resumeWrite (file : OpenFileId) (buffers : List UserBuffer) (count written : Nat) :
    Action (Pipe.resumeWrite file buffers count written) := by
  unfold Pipe.resumeWrite
  repeat' first | with_reducible apply getPipe | with_reducible apply writePass | retry_action

private theorem readPass (file : OpenFileId) (opened : OpenFile) (id : PipeId) (bs : List UserBuffer)
    (n : Nat) (first : Bool) : Action ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readPass)
      file opened id bs n first) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.readPass))))
  have ofCount (a c : Nat) : Action (Pipe.ReadChoice.ofCount a c) := by
    apply read; unfold Pipe.ReadChoice.ofCount; repeat' reads_step
  repeat' first
    | with_reducible apply getPipe
    | with_reducible apply pipeOf
    | with_reducible apply block
    | with_reducible exact Action.readCountR
    | with_reducible apply ofCount
    | with_reducible apply Action.discarded
    | with_reducible apply Action.scatterWithCount
    | with_reducible apply setPipe
    | with_reducible apply notifyWriters
    | with_reducible apply notifyReaders
    | retry_action

private theorem pipeRead (file : OpenFileId) (bs : List UserBuffer) (n : Nat) : Action (Pipe.resumeRead file bs n) := by
  unfold Pipe.resumeRead
  repeat' first | with_reducible apply getPipe | with_reducible apply readPass | retry_action

private theorem interruptRead (file : OpenFileId) : Action (Pipe.interruptRead file) := by
  unfold Pipe.interruptRead
  repeat' first | with_reducible apply getPipe | with_reducible apply pipeOf | retry_action

private theorem interruptWrite (file : OpenFileId) (written : Nat) : Action (Pipe.interruptWrite file written) := by
  unfold Pipe.interruptWrite
  repeat' first
    | with_reducible apply getPipe | with_reducible apply pipeOf
    | with_reducible apply notifyAfterWrite | retry_action

private theorem Yields.wait4DoWait (target : WaitTarget) (addr usage : BitVec 64) (nohang : Bool) :
    Yields ((privconst% LinuxUser.Syscalls.Wait4 LinuxUser.Syscalls.Wait4.doWait) target addr usage nohang) := by
  have hru : Action (LinuxUser.Syscalls.Wait4.UsageChoice.read) := by
    unfold LinuxUser.Syscalls.Wait4.UsageChoice.read
    repeat' retry_action
  have hdump : Action LinuxUser.Syscalls.Wait4.DumpChoice.read := by
    unfold LinuxUser.Syscalls.Wait4.DumpChoice.read
    repeat' retry_action
  have hsw (cd st) : Action ((privconst% LinuxUser.Syscalls.Wait4 LinuxUser.Syscalls.Wait4.statusWord) cd st) := by
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Wait4 `LinuxUser.Syscalls.Wait4.statusWord))))
    cases st <;> repeat' first | with_reducible exact hdump | retry_action
  apply Ends.yields; intro k
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Wait4 `LinuxUser.Syscalls.Wait4.doWait))))
  refine Ends.seq (From.of_action Action.task) fun caller => ?_
  apply Ends.getContext; intro ctx saved
  repeat' peel_jp
  split
  · repeat' first
      | with_reducible exact Ends.of_yields (Yields.ret _)
      | with_reducible exact Ends.of_yields (Yields.block _)
      | split
  · refine Ends.seq (From.of_action (Action.selectChild _ _ _)) fun p => ?_
    refine Ends.seq (From.of_action hru) fun own => ?_
    repeat' peel_jp
    · have hmp := RefKept.modifyProcess (ctx.kernel.reapProcess p.1) caller.process
        (fun parent => { parent with reapedUsage := parent.reapedUsage.add (p.2.1.reapedUsage.add own) })
        (fun _ => rfl)
      with_reducible apply Ends.seq
      · exact From.set ((saved.trans (RefKept.reapProcess ctx.kernel p.1)).trans hmp)
      · intro _
        refine Ends.of_yields ?_
        repeat' first
          | with_reducible apply hsw
          | with_reducible apply Action.write32
          | with_reducible apply Action.writeBytes
          | with_reducible apply Yields.ret
          | with_reducible apply Yields.stop
          | with_reducible refine Yields.bind ?_ (fun _ => ?_)
          | retry_action
    · apply Ends.branch
      · with_reducible apply Ends.seq
        · exact From.of_action (Action.stop _)
        · intro _; use_jp
      · use_jp

private theorem Yields.wait4Resume (target : WaitTarget) (addr usage : BitVec 64) :
    Yields (Wait4.resume target addr usage) := Yields.wait4DoWait target addr usage false

set_option maxHeartbeats 1400000 in
private theorem chosen {tid t e w op} (gate : GateWait w) (pick : Resume.ChosenBody tid t e w op) : Action op := by
  cases w <;> try exact False.elim gate
  case socket w =>
    cases w <;> try exact False.elim gate
    rename_i w
    cases w <;> cases pick <;> rename_i eq <;> cases eq <;> first | apply connect | apply resumeSend | apply resumeReceive
  case pipeRead | pipeReadv | pipeWrite | pipeWritev =>
    cases pick <;> rename_i eq <;> cases eq <;> first | apply interruptRead | apply pipeRead | apply interruptWrite | apply resumeWrite
  case child =>
    cases pick <;> rename_i eq <;> cases eq <;> first | apply Action.ret | exact fun ran => (Yields.wait4Resume _ _ _ ran).1
  case pause => cases pick <;> rename_i eq <;> cases eq <;> apply Action.ret
  case sleep =>
    cases pick <;> rename_i eq <;> cases eq
    · unfold Time.Nanosleep.interrupt
      repeat' first | with_reducible apply Action.writeBytes | with_reducible apply Action.readTime | retry_action
    · intro c last out ran
      obtain ⟨_,eq⟩ := Contracts.Sink.sleep_resume_time ran
      rw [eq]; exact RefKept.of_fields

private theorem traced {k u tid task entry wait} (gate : GateWait wait)
    (trace : Resume.RetryTrace k u tid task entry wait) : RefKept k u := by
  cases trace with
  | @intro body c mid out committed es pick src ran rec releases =>
    have started : RefKept k c.kernel := src ▸ RefKept.of_fields
    have acted := started.trans (chosen gate pick ran)
    have recorded : RefKept k committed := by
      cases rec with
      | returns => exact acted.trans RefKept.of_fields
      | blocked | exits => exact acted
    exact (recorded.trans RefKept.of_fields).trans (RefKept.releaseOpenFilesChecked releases)

/-- An accepted gate retry runs one of the wait handlers admitted by the machine invariant.
The selected task, stack growth, file release and driver sweep each preserve the same bound. -/
theorem resume {s u : KernelState} {tid answers es} (mi : MachineInv s)
    (step : Engine.step P s (.resume tid answers) = .next u es) : RefKept s.external u.external := by
  obtain ⟨r, ran, rfl⟩ := Resume.resume_cases step
  obtain ⟨v, last, body, kr⟩ := Resume.run_value ran
  change RefKept s.external r.kernel
  rw [kr]
  obtain ⟨_, facts⟩ := mi.procs
  unfold Syscalls.resume at body
  apply KernelFrame.stack_retries (Q := fun _ k => RefKept s.external k) _ body
  intro c last v grows ok
  have before : RefKept s.external c.kernel := grows.induct_state (A := RefKept s.external) (.refl _) (by
    intro k id start count m h prior
    exact prior.trans (RefKept.grow k _ _ _ _ _ (fun _ old => mapping_file_bound old h)))
  have ready := (Handled.of_quiet grows.quiet).ready
    (Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions)
  have sockets := grows.induct_state (A := OnlyVsockSockets) mi.sockets (by
    intro k id start count m _ hs
    unfold StackGrowth.grow
    split <;> exact hs)
  have waits := (facts.waits.of_tasks grows.quiet.tasks) tid
  unfold Syscalls.withDriverReleaseOnCompletion at ok
  have tail := Transfers.run_get_bind ok
  split at tail
  rotate_left
  · cases tail
  obtain ⟨value,mid,act,tail⟩ := run_bind_ok tail
  obtain ⟨t,e,w,found,phase,_,_,trace⟩ := Resume.resumeStep_trace ready sockets waits act
  have after := before.trans (traced (waits _ _ _ found phase) trace)
  have tail := Transfers.run_get_bind tail
  split at tail
  · obtain ⟨_,next,sweep,done_⟩ := run_bind_ok tail
    cases done_; exact after.trans (Action.driverRelease _ sweep)
  · cases tail; exact after

end ProvableZdr.Gate.Proof.Files.Ref.Retry
