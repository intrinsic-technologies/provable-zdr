import ProvableZdr.Gate.Contracts.Receive.Pid1KeepCore
import ProvableZdr.Gate.Proof.Machine.ChildResume
import ProvableZdr.Gate.Proof.Machine.ChildCensus
import ProvableZdr.Gate.Proof.Machine.ChildExecve
import ProvableZdr.Gate.LinuxLemmas.Execve
import ProvableZdr.Gate.Proof.Machine.ChildOpen
import ProvableZdr.Gate.Proof.Machine.ChildInstall
import ProvableZdr.Gate.Proof.Machine.ChildIoctl
import ProvableZdr.Gate.Proof.Machine.ChildDescriptors

/-! # Visible-context preservation across child `.reply` and `.resume` steps

Proves `Receive.Pid1VisibleKept`: whenever PID 1 has a visible user context
(`Control.scrubContext s = some ctx`), any accepted `.reply` or `.resume` step keeps
`Control.scrubContext u = some ctx`.

* For `.reply`: `Control.selected s` is impossible (an active `.user` task rejects `.reply`), so
  PID 1 is `.parked ctx` and `s.external.current ≠ some pid1`. Every child branch (`pendingSyscall?`
  on the 21 child syscall numbers from `childGateNumbers ++ Llama2c.allowedNumbers`, `.exiting`,
  `.exec`, `.starting`) preserves `Pid1Keep`, keeping PID 1 at `.parked ctx`.
* For `.resume tid answers`: since PID 1 is `.user` or `.parked ctx`, the blocked task `tid`
  satisfies `tid ≠ pid1`. `Resume.resumeStep_trace` runs the wait body from
  `Resume.started ctx.kernel tid task entry` (where `current = some tid ≠ some pid1`, so `ChildCtx`
  holds even when PID 1 is currently selected in `.user` mode), preserves `Pid1Keep` across all
  `GateWait` operations, records the outcome on `tid ≠ pid1`, restores `current` (keeping
  `some pid1` when PID 1 was selected since PID 1 has `exitWork = none`), and releases open files
  and unheld driver objects quietly.
-/

namespace ProvableZdr.Gate.Proof.Receive
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open ProvableZdr.Gate.Proof

/-! ## Additional `SafeYields` and `Safe` transfer / wait helpers -/

def SafeYields {α : Type} (op : SysM α) (post : α → Prop) : Prop :=
  ∀ {ctx last : Context} {v : α}, ChildCtx ctx.kernel → op.run ctx = .ok (v, last) →
    Pid1Keep ctx.kernel last.kernel ∧ post v

namespace SafeYields

theorem ret {α : Type} {post : α → Prop} (x : α) (hx : post x) : SafeYields (pure x) post := by
  rintro _ _ _ _ ⟨⟩; exact ⟨.refl _, hx⟩

theorem stop {α : Type} {post : α → Prop} (err : Stop) : SafeYields (throw err) post := by
  rintro _ _ _ _ ⟨⟩

theorem bind {α β : Type} {a : SysM α} {f : α → SysM β} {post : β → Prop}
    (ha : Safe a) (hf : ∀ x, SafeYields (f x) post) : SafeYields (a >>= f) post := by
  intro ctx last v hc ran
  obtain ⟨x, mid, r1, r2⟩ := run_bind_ok ran
  have k1 := ha hc r1
  obtain ⟨k2, pv⟩ := hf x (k1.ctx hc) r2
  exact ⟨k1.trans k2, pv⟩

theorem bind_post {α β : Type} {a : SysM α} {f : α → SysM β} {midP : α → Prop} {post : β → Prop}
    (ha : SafeYields a midP) (hf : ∀ x, midP x → SafeYields (f x) post) : SafeYields (a >>= f) post := by
  intro ctx last v hc ran
  obtain ⟨x, mid, r1, r2⟩ := run_bind_ok ran
  obtain ⟨k1, mx⟩ := ha hc r1
  obtain ⟨k2, pv⟩ := hf x mx (k1.ctx hc) r2
  exact ⟨k1.trans k2, pv⟩

theorem branch {α : Type} {post : α → Prop} (c : Prop) [Decidable c] (yes no : SysM α)
    (l : SafeYields yes post) (r : SafeYields no post) : SafeYields (if c then yes else no) post := by
  split <;> assumption

theorem loop {α β : Type} (inv : β → Prop) (items : List α) (init : β)
    (f : α → β → SysM (ForInStep β)) (start : inv init)
    (each : ∀ x b, inv b → SafeYields (f x b) (fun step => inv step.value)) :
    SafeYields (forIn items init f) inv := by
  induction items generalizing init with
  | nil => exact ret init start
  | cons x xs ih =>
    rw [List.forIn_cons]
    refine bind_post (each x init start) (fun step kept => ?_)
    cases step with
    | done b => exact ret b kept
    | yield b => exact ih b kept

theorem range {β : Type} (inv : β → Prop) (r : Std.Legacy.Range) (init : β)
    (f : Nat → β → SysM (ForInStep β)) (start : inv init)
    (each : ∀ i b, inv b → SafeYields (f i b) (fun step => inv step.value)) :
    SafeYields (forIn r init f) inv := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact loop inv _ init f start each

end SafeYields

def SafeEarlyOk {σ : Type} (r : Option Outcome × σ) : Prop :=
  ∀ out, r.1 = some out → NoSignalRestore out

namespace SafeEarlyOk

theorem none {σ : Type} (s : σ) : SafeEarlyOk (none, s) := by
  intro _ h; cases h

theorem returns {σ : Type} (v : BitVec 64) (s : σ) : SafeEarlyOk (some (.returns v), s) := by
  intro _ h; cases h; exact fun _ _ => nofun

theorem done_none {σ : Type} (s : σ) :
    SafeYields (pure (ForInStep.done ((Option.none : Option Outcome), s)) : SysM _)
      (fun step => SafeEarlyOk step.value) :=
  SafeYields.ret (post := fun step => SafeEarlyOk step.value)
    (ForInStep.done ((Option.none : Option Outcome), s)) (none s)

theorem yield_none {σ : Type} (s : σ) :
    SafeYields (pure (ForInStep.yield ((Option.none : Option Outcome), s)) : SysM _)
      (fun step => SafeEarlyOk step.value) :=
  SafeYields.ret (post := fun step => SafeEarlyOk step.value)
    (ForInStep.yield ((Option.none : Option Outcome), s)) (none s)

theorem done_returns {σ : Type} (v : BitVec 64) (s : σ) :
    SafeYields (pure (ForInStep.done (some (Outcome.returns v), s)) : SysM _)
      (fun step => SafeEarlyOk step.value) :=
  SafeYields.ret (post := fun step => SafeEarlyOk step.value)
    (ForInStep.done (some (Outcome.returns v), s)) (returns v s)

theorem out {σ : Type} {r : Option Outcome × σ} (h : SafeEarlyOk r) {o : Outcome}
    (eq : r.1 = some o) : SafeOutcome (pure o : SysM Outcome) :=
  SafeOutcome.ret o (h o eq)

end SafeEarlyOk

theorem SafeOutcome.bind_yields {α : Type} {a : SysM α} {midP : α → Prop} {f : α → SysM Outcome}
    (ha : SafeYields a midP) (hf : ∀ x, midP x → SafeOutcome (f x)) : SafeOutcome (a >>= f) :=
  SafeYields.bind_post ha hf

theorem Safe.discard_safe {α : Type} {op : SysM α} (h : Safe op) : Safe (discard op) := by
  intro ctx last v hc ran
  have mapped : ((fun _ => ()) <$> op).run ctx = .ok (v, last) := ran
  rw [StateT.run_map] at mapped
  cases inner : op.run ctx with
  | error stop => rw [inner] at mapped; cases mapped
  | ok pair =>
    obtain ⟨x, mid⟩ := pair
    rw [inner] at mapped; cases mapped
    exact h hc inner

theorem Safe.discardAnswer : Safe (discard readAnswer) := Safe.discard_safe Safe.answer

theorem SafeEnds.returns {k : KernelData} (v : BitVec 64) : SafeEnds k (pure (.returns v) : SysM Outcome) :=
  SafeEnds.of_outcome (SafeOutcome.returns v)

theorem SafeEnds.blocked {k : KernelData} : SafeEnds k (pure .blocked : SysM Outcome) :=
  SafeEnds.of_outcome SafeOutcome.blocked

theorem SafeEnds.exits {k : KernelData} : SafeEnds k (pure .exits : SysM Outcome) :=
  SafeEnds.of_outcome SafeOutcome.exits

theorem SafeEnds.block {k : KernelData} (w : Wait) : SafeEnds k (LinuxUser.Syscalls.block w) :=
  SafeEnds.of_outcome (SafeOutcome.block w)

theorem SafeEnds.stop {k : KernelData} (err : Stop) : SafeEnds k (throw err) :=
  SafeEnds.of_outcome (SafeOutcome.stop err)

macro "sends_step" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible apply SafeEnds.returns
  | with_reducible exact SafeEnds.blocked
  | with_reducible exact SafeEnds.exits
  | with_reducible apply SafeEnds.stop
  | with_reducible apply SafeEnds.block
  | with_reducible refine SafeEnds.getContext _ (fun _ saved => ?_)
  | with_reducible apply SafeEnds.branch
  | with_reducible refine SafeEnds.seq ?_ (fun _ => ?_)
  | split)

/-! ## Pipes, regular files, AF_VSOCK sockets, wait4, and sleep under `Pid1Keep` -/

private theorem safe_scatterCount (buffers : List UserBuffer) (bytes : List UInt8) (count : Nat) :
    Safe (LinuxUser.Syscalls.Files.scatterWithCount buffers bytes count) := by
  unfold LinuxUser.Syscalls.Files.scatterWithCount
  repeat' first
    | with_reducible refine Safe.loop _ _ _ (fun _ _ => ?_)
    | with_reducible apply Safe.writeBytesEnd
    | safe_step

/-! Read-ahead readers of lean-x86: they look at the reply and change no kernel. -/

private theorem safe_peekAnswer : Safe LinuxUser.Syscalls.peekAnswer? := by
  unfold LinuxUser.Syscalls.peekAnswer?; repeat' safe_step

private theorem safe_peekError : Safe LinuxUser.Syscalls.peekError? := by
  unfold LinuxUser.Syscalls.peekError?
  repeat' first | with_reducible exact safe_peekAnswer | safe_step

private theorem safe_peekAnswers (n : Nat) : Safe (LinuxUser.Syscalls.peekAnswers n) := by
  unfold LinuxUser.Syscalls.peekAnswers; repeat' safe_step

private theorem safe_readCount : Safe LinuxUser.Syscalls.readCount := by
  unfold LinuxUser.Syscalls.readCount; repeat' safe_step

private theorem safe_ofCount (available n : Nat) :
    Safe (LinuxUser.Syscalls.Pipe.ReadChoice.ofCount available n) := by
  unfold LinuxUser.Syscalls.Pipe.ReadChoice.ofCount; repeat' safe_step

private theorem safe_writeChoiceRead (chunks : Nat) :
    Safe (LinuxUser.Syscalls.Pipe.WriteChoice.read chunks) := by
  unfold LinuxUser.Syscalls.Pipe.WriteChoice.read
  repeat' first
    | with_reducible exact safe_peekAnswers _
    | with_reducible exact Safe.discardAnswer
    | safe_step

private theorem safe_readBuffers (buffers : List UserBuffer) (count : Nat) (fault : Option Nat) :
    Safe (LinuxUser.Syscalls.Files.readBuffers buffers count fault) := by
  unfold LinuxUser.Syscalls.Files.readBuffers
  repeat' first
    | with_reducible refine Safe.loop _ _ _ (fun _ _ => ?_)
    | safe_step

private theorem safe_getPipe (file : OpenFileId) :
    Safe ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.getPipe) file) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.getPipe))))
  repeat' safe_step

private theorem safe_pipeOf (id : PipeId) :
    Safe ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.pipeOf) id) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.pipeOf))))
  repeat' safe_step

private theorem safe_setPipe (id : PipeId) (pipe : LinuxUser.Pipe) :
    Safe ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.setPipe) id pipe) :=
  Safe.updateSame (fun k => { k with pipes := k.pipes.insert id pipe })

private theorem safe_notifyReaders (id : PipeId) :
    Safe ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyReaders) id) :=
  Safe.update _ (fun k _ => Pid1Keep.of_quiet (Quiet.notifyPipeReaders k id _))

private theorem safe_notifyWriters (id : PipeId) :
    Safe ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyWriters) id) :=
  Safe.update _ (fun k _ => Pid1Keep.of_quiet (Quiet.notifyPipeWriters k id _))

private theorem safe_notifyAfterWrite (id : PipeId) (first : Bool) :
    Safe ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyAfterWrite) id first) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.notifyAfterWrite))))
  repeat' first
    | with_reducible apply safe_notifyReaders
    | with_reducible apply safe_notifyWriters
    | safe_step

private theorem safe_pipeReadPass (file : OpenFileId) (opened : OpenFile) (id : PipeId)
    (buffers : List UserBuffer) (count : Nat) (first : Bool) :
    SafeOutcome ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readPass)
      file opened id buffers count first) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.readPass))))
  repeat' first
    | with_reducible apply safe_pipeOf
    | with_reducible exact safe_readCount
    | with_reducible apply safe_ofCount
    | with_reducible exact Safe.discard_safe (safe_scatterCount ..)
    | with_reducible apply safe_scatterCount
    | with_reducible apply safe_setPipe
    | with_reducible apply safe_notifyReaders
    | with_reducible apply safe_notifyWriters
    | sout_step
    | safe_step

private theorem safe_pipeReadIterator (file : OpenFileId) (opened : OpenFile) (id : PipeId)
    (buffers : List UserBuffer) (count : Nat) :
    SafeOutcome ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readIterator)
      file opened id buffers count) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.readIterator))))
  repeat' first
    | with_reducible apply safe_pipeReadPass
    | with_reducible apply safe_pipeOf
    | sout_step
    | safe_step

private theorem safe_pipeRead (file : OpenFileId) (opened : OpenFile) (id : PipeId)
    (buffer count : BitVec 64) : SafeOutcome (Pipe.read file opened id buffer count) :=
  safe_pipeReadIterator file opened id _ _

private theorem safe_tkillSend (tid : Tid) (task : Task) (sig : Nat) (code : BitVec 32) :
    Safe (Tkill.send tid task sig code) :=
  fun hc ran => (SafeOutcome.tkillSend tid task sig code hc ran).1

set_option maxHeartbeats 3000000 in
private theorem safe_pipeWritePass (file : OpenFileId) (opened : OpenFile) (id : PipeId)
    (buffers : List UserBuffer) (count written : Nat) (first : Bool) :
    SafeOutcome ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.writePass)
      file opened id buffers count written first) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.writePass))))
  repeat' first
    | with_reducible apply safe_tkillSend
    | with_reducible apply safe_pipeOf
    | with_reducible apply safe_setPipe
    | with_reducible apply safe_notifyAfterWrite
    | with_reducible apply safe_notifyReaders
    | with_reducible exact Safe.discardAnswer
    | with_reducible apply safe_writeChoiceRead
    | with_reducible refine Safe.loop _ _ _ (fun _ _ => ?_)
    | with_reducible apply safe_readBuffers
    | sout_step
    | safe_step

private theorem safe_pipeWrite (file : OpenFileId) (opened : OpenFile) (id : PipeId)
    (buffer count : BitVec 64) : SafeOutcome (Pipe.write file opened id buffer count) := by
  unfold Pipe.write
  repeat' first
    | with_reducible exact safe_pipeWritePass ..
    | sout_step
    | safe_step

private theorem safe_pipeVector (file : OpenFileId) (opened : OpenFile) (id : PipeId)
    (address : BitVec 64) (count : BitVec 32) (writing : Bool) :
    SafeOutcome (Pipe.vector file opened id address count writing) := by
  unfold Pipe.vector
  repeat' first
    | with_reducible exact safe_pipeWritePass ..
    | with_reducible exact safe_pipeReadIterator ..
    | sout_step
    | safe_step

/-! ### AF_VSOCK helpers -/

private theorem safe_vsockHeld (file : OpenFileId) :
    Safe ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.held) file) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Socket.Vsock `LinuxUser.Syscalls.Socket.Vsock.held))))
  unfold Socket.heldSocket
  repeat' safe_step
  all_goals rintro _ _ _ _ ⟨⟩

private theorem safe_vsockSetState (id : SocketId) (st : Socket.VsockState) :
    Safe ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.setState) id st) :=
  Safe.updateSame (fun k => k.modifySocket id ({ · with protocolState := .vsock st }))

private theorem safe_networkEmit (id : SocketId) (out : Socket.NetworkOutput) :
    Safe (LinuxUser.Syscalls.Socket.Network.emit id out) := by
  rintro _ _ _ _ ⟨⟩; exact .refl _

private theorem safe_messageGather (buffers : List UserBuffer) (count : Nat) :
    Safe (LinuxUser.Syscalls.Socket.Message.gather buffers count) := by
  unfold LinuxUser.Syscalls.Socket.Message.gather
  repeat' first
    | with_reducible exact safe_peekAnswers _
    | with_reducible exact Safe.discardAnswer
    | with_reducible exact Safe.discard_safe (safe_readBuffers ..)
    | with_reducible apply safe_readBuffers
    | safe_step

private theorem safe_vsockWait (iter : SocketTransfer) (wait : VsockWait) :
    SafeOutcome ((privconst% LinuxUser.Syscalls.Socket.Vsock
      LinuxUser.Syscalls.Socket.Vsock.waitFor) iter wait) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Socket.Vsock `LinuxUser.Syscalls.Socket.Vsock.waitFor))))
  unfold LinuxUser.Syscalls.Socket.Stream.stopped
  repeat' first
    | sout_step
    | safe_step

private theorem safe_brokenPipe (completed : Nat) (flags : BitVec 32) :
    SafeOutcome (Socket.Stream.brokenPipe completed flags) := by
  unfold Socket.Stream.brokenPipe LinuxUser.Syscalls.Socket.Stream.stopped
  repeat' first
    | (refine SafeOutcome.bind_post (SafeOutcome.tkillSend _ _ _ _) (fun _ good => ?_))
    | (exact SafeOutcome.ret _ (by assumption))
    | sout_step
    | safe_step

set_option maxHeartbeats 2000000 in
private theorem safe_vsockReceive (iter : SocketTransfer) (resuming : Bool) :
    SafeOutcome (Socket.Vsock.receive iter resuming) := by
  unfold Socket.Vsock.receive
  repeat' first
    | with_reducible exact safe_vsockWait ..
    | (refine SafeOutcome.bind_post (safe_vsockWait ..) (fun _ good => SafeOutcome.ret _ good))
    | with_reducible apply safe_vsockHeld
    | with_reducible apply safe_vsockSetState
    | with_reducible exact safe_readCount
    | with_reducible apply safe_scatterCount
    | sout_step
    | safe_step

set_option maxHeartbeats 2000000 in
private theorem safe_vsockSend (iter : SocketTransfer) :
    SafeOutcome (Socket.Vsock.send iter) := by
  unfold Socket.Vsock.send LinuxUser.Syscalls.Socket.Stream.stopped
  repeat' first
    | with_reducible exact safe_brokenPipe _ _
    | with_reducible exact safe_vsockWait ..
    | (refine SafeOutcome.bind_yields (SafeYields.range SafeEarlyOk _ _ _ (SafeEarlyOk.none _) (fun _ _ kept => ?_)) (fun _ good => ?_))
    | with_reducible exact SafeEarlyOk.done_none _
    | with_reducible exact SafeEarlyOk.yield_none _
    | with_reducible exact SafeEarlyOk.done_returns _ _
    | (exact SafeEarlyOk.out (by assumption) (by assumption))
    | with_reducible apply SafeYields.stop
    | with_reducible apply SafeYields.branch
    | with_reducible refine SafeYields.bind ?_ (fun _ => ?_)
    | with_reducible apply safe_vsockHeld
    | with_reducible apply safe_messageGather
    | with_reducible apply safe_networkEmit
    | with_reducible apply safe_vsockSetState
    | sout_step
    | safe_step

/-! ### Resume wait bodies under `SafeOutcome` -/

private theorem safe_pipeResumeRead (file : OpenFileId) (buffers : List UserBuffer) (count : Nat) :
    SafeOutcome (Pipe.resumeRead file buffers count) := by
  unfold Pipe.resumeRead
  repeat' first
    | with_reducible exact safe_pipeReadPass ..
    | with_reducible apply safe_getPipe
    | sout_step
    | safe_step

private theorem safe_pipeInterruptRead (file : OpenFileId) :
    SafeOutcome (Pipe.interruptRead file) := by
  unfold Pipe.interruptRead
  repeat' first
    | with_reducible apply safe_getPipe
    | with_reducible apply safe_pipeOf
    | sout_step
    | safe_step

private theorem safe_pipeResumeWrite (file : OpenFileId) (buffers : List UserBuffer)
    (count written : Nat) : SafeOutcome (Pipe.resumeWrite file buffers count written) := by
  unfold Pipe.resumeWrite
  repeat' first
    | with_reducible exact safe_pipeWritePass ..
    | with_reducible apply safe_getPipe
    | sout_step
    | safe_step

private theorem safe_pipeInterruptWrite (file : OpenFileId) (written : Nat) :
    SafeOutcome (Pipe.interruptWrite file written) := by
  unfold Pipe.interruptWrite
  repeat' first
    | with_reducible apply safe_getPipe
    | with_reducible apply safe_pipeOf
    | with_reducible apply safe_notifyAfterWrite
    | sout_step
    | safe_step

private theorem safe_vsockResumeConnect (file : OpenFileId) (interrupt : Bool) :
    SafeOutcome (Socket.Vsock.resumeConnect file interrupt) := by
  unfold Socket.Vsock.resumeConnect
  repeat' first
    | with_reducible apply safe_vsockHeld
    | with_reducible apply safe_vsockSetState
    | sout_step
    | safe_step

private theorem safe_vsockResumeTransfer (iter : SocketTransfer) (sending interrupt : Bool) :
    SafeOutcome (Socket.Vsock.resumeTransfer iter sending interrupt) := by
  unfold Socket.Vsock.resumeTransfer LinuxUser.Syscalls.Socket.Stream.stopped
  repeat' first
    | with_reducible exact safe_vsockSend ..
    | with_reducible exact safe_vsockReceive ..
    | with_reducible apply safe_vsockHeld
    | sout_step
    | safe_step

private theorem safe_sleepResume (sleep : Sleep) : SafeOutcome (Time.Nanosleep.resume sleep) := by
  unfold Time.Nanosleep.resume Time.readExpiry Time.readAtOrAfter
  repeat' first
    | with_reducible refine Safe.discard_safe ?_
    | sout_step
    | safe_step

private theorem safe_sleepInterrupt (sleep : Sleep) : SafeOutcome (Time.Nanosleep.interrupt sleep) := by
  unfold Time.Nanosleep.interrupt
  repeat' first
    | sout_step
    | safe_step

private theorem safe_selectChild {α : Type} (pidOf : α → ProcessId) (first : α) (others : List α) :
    Safe (Syscalls.selectChild pidOf first others) := by
  unfold Syscalls.selectChild
  repeat' safe_step

private theorem safe_dumpChoice : Safe LinuxUser.Syscalls.Wait4.DumpChoice.read := by
  unfold LinuxUser.Syscalls.Wait4.DumpChoice.read; repeat' safe_step

private theorem safe_statusWord (dumped : Option Bool) (status : ExitStatus) :
    Safe ((privconst% LinuxUser.Syscalls.Wait4 LinuxUser.Syscalls.Wait4.statusWord) dumped status) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Wait4 `LinuxUser.Syscalls.Wait4.statusWord))))
  repeat' first | with_reducible exact safe_dumpChoice | safe_step

private theorem safe_readUsage :
    Safe LinuxUser.Syscalls.Wait4.UsageChoice.read := by
  unfold LinuxUser.Syscalls.Wait4.UsageChoice.read
  repeat' safe_step

set_option maxHeartbeats 1600000 in
private theorem safe_doWait (target : WaitTarget) (address usage : BitVec 64) (nohang : Bool) :
    SafeOutcome ((privconst% LinuxUser.Syscalls.Wait4 LinuxUser.Syscalls.Wait4.doWait)
      target address usage nohang) := by
  apply SafeEnds.outcome
  intro origin _
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Wait4 `LinuxUser.Syscalls.Wait4.doWait))))
  repeat' first
    | (apply SafeFrom.set
       exact Pid1Keep.trans (by assumption)
         ((Pid1Keep.reapProcess _ _).trans (Pid1Keep.modifyProcess _ _ _ (fun _ => rfl))))
    | with_reducible apply SafeFrom.of_safe (safe_selectChild ..)
    | with_reducible exact SafeFrom.of_safe safe_readUsage
    | with_reducible apply SafeFrom.of_safe (safe_statusWord ..)
    | with_reducible apply SafeFrom.of_safe (Safe.writeBytes _ _ true)
    | sends_step
    | sfrom_step

private theorem safe_chosenBody {tid : Tid} {task : Task} {entry : SyscallEntry} {wait : Wait}
    {body : SysM Outcome} (gate : GateWait wait)
    (chosen : Resume.ChosenBody tid task entry wait body) : SafeOutcome body := by
  cases wait <;> try exact False.elim gate
  case pipeRead file buffer count =>
    cases chosen with
    | interrupt h => cases h; exact safe_pipeInterruptRead _
    | retry h => cases h; exact safe_pipeResumeRead _ _ _
    | signal h => cases h
  case pipeWrite file buffer count written =>
    cases chosen with
    | interrupt h => cases h; exact safe_pipeInterruptWrite _ _
    | retry h => cases h; exact safe_pipeResumeWrite _ _ _ _
    | signal h => cases h
  case pipeReadv file buffers count =>
    cases chosen with
    | interrupt h => cases h; exact safe_pipeInterruptRead _
    | retry h => cases h; exact safe_pipeResumeRead _ _ _
    | signal h => cases h
  case pipeWritev file buffers count written =>
    cases chosen with
    | interrupt h => cases h; exact safe_pipeInterruptWrite _ _
    | retry h => cases h; exact safe_pipeResumeWrite _ _ _ _
    | signal h => cases h
  case child target status usage =>
    cases chosen with
    | interrupt h => cases h; exact SafeOutcome.returns _
    | retry h => cases h; exact safe_doWait _ _ _ _
    | signal h => cases h
  case pause =>
    cases chosen with
    | interrupt h => cases h
    | retry h => cases h
    | signal h => cases h; exact SafeOutcome.returns _
  case sleep sl =>
    cases chosen with
    | interrupt h => cases h; exact safe_sleepInterrupt _
    | retry h => cases h; exact safe_sleepResume _
    | signal h => cases h
  case socket w =>
    cases w <;> try exact False.elim gate
    rename_i vw
    cases vw with
    | connect file =>
      cases chosen with
      | interrupt h => cases h; exact safe_vsockResumeConnect _ _
      | retry h => cases h; exact safe_vsockResumeConnect _ _
      | signal h => cases h
    | send iter =>
      cases chosen with
      | interrupt h => cases h; exact safe_vsockResumeTransfer _ _ _
      | retry h => cases h; exact safe_vsockResumeTransfer _ _ _
      | signal h => cases h
    | receive iter =>
      cases chosen with
      | interrupt h => cases h; exact safe_vsockResumeTransfer _ _ _
      | retry h => cases h; exact safe_vsockResumeTransfer _ _ _
      | signal h => cases h

/-! ## Regular-file & socket transfer syscalls (`0, 1, 19, 20`) -/

section TransfersSafe
open LinuxUser.Syscalls.Files

private theorem safe_deviceGap (call : String) (md : FileMetadata) :
    Safe (gapOnDeviceNodeOrDevtmpfsFile call md) := by
  unfold gapOnDeviceNodeOrDevtmpfsFile deviceNodeGap
  repeat' safe_step

private theorem safe_iovecsAccess (a : AddressSpace.Access) (buffers : List Iovec) (count : Nat) :
    Safe (checkIovecsAccess a buffers count) := by
  induction buffers generalizing count with
  | nil => simp only [checkIovecsAccess]; exact Safe.ret ()
  | cons _ _ ih =>
    cases count with
    | zero => simp only [checkIovecsAccess]; exact Safe.ret ()
    | succ _ =>
      simp only [checkIovecsAccess]
      repeat' first | with_reducible apply ih | safe_step

private theorem safe_readChoice (call : String) (pos : TransferPosition) (k : KernelData)
    (ctx : ReadTransferContext) (reg : Option (ReadRegularContext k ctx)) :
    Safe (readTransferChoice call pos k ctx reg) := by
  unfold readTransferChoice
  repeat' safe_step

private theorem safe_writeError (err : Errno) : Safe (WriteError.read err) := by
  unfold WriteError.read; repeat' safe_step

private theorem safe_beforeCeiling (md : FileMetadata) :
    Safe (WriteError.readBeforeSizeCeiling md) := by
  unfold WriteError.readBeforeSizeCeiling
  repeat' first
    | with_reducible exact safe_peekAnswer
    | with_reducible exact safe_peekError
    | with_reducible apply safe_writeError
    | safe_step

private theorem safe_beforeSeal (md : FileMetadata) (changes : Bool) :
    Safe (WriteError.readBeforeSeal md changes) := by
  unfold WriteError.readBeforeSeal
  repeat' first
    | with_reducible exact safe_peekAnswer
    | with_reducible exact safe_peekError
    | safe_step

private theorem safe_atLimit (md : FileMetadata) : Safe (WriteError.readAtFileSizeLimit md) := by
  unfold WriteError.readAtFileSizeLimit failAtFileSizeLimit
  repeat' first
    | with_reducible exact safe_peekAnswer
    | with_reducible exact safe_peekError
    | with_reducible exact Safe.sendFileSizeSignal
    | with_reducible apply safe_beforeCeiling
    | safe_step

private theorem safe_limitRefusal (md : FileMetadata) (of : OpenFile) (lim : ResourceLimit)
    (pos req : Nat) : Safe (limitRefusal? md of lim pos req) := by
  unfold limitRefusal?
  repeat' first
    | with_reducible apply safe_atLimit
    | with_reducible apply safe_beforeCeiling
    | safe_step

private theorem safe_writeChoice (call : String) (pos : TransferPosition) (k : KernelData)
    (ctx : WriteTransferContext) (md : FileMetadata) (reg : Option (WriteRegularContext k ctx)) :
    Safe (writeTransferChoice call pos k ctx md reg) := by
  unfold writeTransferChoice
  repeat' first | with_reducible apply safe_writeError | safe_step

private theorem safe_writeRefusal {origin k : KernelData} (saved : Pid1Keep origin k)
    (call : String) (md : FileMetadata) (creds : Credentials) (file : FileId) (of : OpenFile)
    (lim : ResourceLimit) (seals : FileSeals) (sz pos req : Nat) (follows : Bool)
    (checkSource : Nat → SysM Unit) (src : ∀ n, Safe (checkSource n)) :
    SafeFrom origin (writeRefusal? k call md creds file of lim seals sz pos req follows checkSource) := by
  unfold writeRefusal?
  repeat' first
    | (apply SafeFrom.effect; exact saved.trans (Pid1Keep.of_quiet (Quiet.removePrivileges ..)))
    | with_reducible apply SafeFrom.of_safe (safe_limitRefusal ..)
    | with_reducible apply SafeFrom.of_safe (safe_beforeSeal ..)
    | with_reducible apply SafeFrom.of_safe (src _)
    | sfrom_step

private theorem safe_gapOnDirect {k : KernelData} {table : FileTable} (call : String)
    (file : LinuxUser.Syscalls.Files.FileContext k table) :
    Safe (LinuxUser.Syscalls.Files.gapOnDirectTransfer call file) := by
  unfold LinuxUser.Syscalls.Files.gapOnDirectTransfer; repeat' safe_step

private theorem safe_immutableRefusal (call : String) (md : FileMetadata) :
    Safe (LinuxUser.Syscalls.Files.immutableRefusal? call md) := by
  unfold LinuxUser.Syscalls.Files.immutableRefusal?
  repeat' first
    | with_reducible exact safe_peekAnswer
    | with_reducible apply safe_writeError
    | safe_step

private theorem safe_readEffect {origin k : KernelData} {table : FileTable}
    (saved : Pid1Keep origin k) (context : Read.FileTarget.Context k table)
    (choice : Read.FileTarget.Choice k context) :
    SafeFrom origin (Read.effect k (.file context) choice) := by
  unfold Read.effect
  dsimp only
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Files.Read.Targets `LinuxUser.Syscalls.Files.Read.FileTarget.effect))))
  repeat' first
    | (apply SafeFrom.effect; exact saved.trans (Pid1Keep.of_quiet (Quiet.offset_after (Quiet.copy (by assumption)) context.openFilePresent _)))
    | (apply SafeFrom.effect; exact saved.trans (Pid1Keep.of_quiet (Quiet.copy (by assumption))))
    | sfrom_step

private theorem safe_readFile {origin k : KernelData} {table : FileTable}
    (saved : Pid1Keep origin k) (d : DescriptorContext k table) (space : AddressSpace)
    (buffer count : BitVec 64) : SafeEnds origin (Read.executeFile d space buffer count) := by
  unfold Read.executeFile ReadRegularContext.checkDestination
  repeat' first
    | with_reducible refine SafeEnds.returning ?_
    | with_reducible apply safe_readEffect saved
    | with_reducible apply SafeFrom.of_safe (safe_deviceGap ..)
    | with_reducible apply SafeFrom.of_safe (safe_gapOnDirect ..)
    | with_reducible apply SafeFrom.of_safe (safe_immutableRefusal ..)
    | with_reducible apply SafeFrom.of_safe (safe_readChoice ..)
    | sends_step
    | sfrom_step

private theorem safe_readvChoice {k : KernelData} {table : FileTable}
    (context : Readv.Context k table) (reg : Option (ReadIovecRegularContext k context.toTransfer)) :
    Safe (Readv.Choice.read k context reg) := by
  unfold Readv.Choice.read; repeat' safe_step

private theorem safe_readvEffect {origin k : KernelData} {table : FileTable}
    (saved : Pid1Keep origin k) (context : Readv.Context k table)
    (choice : Readv.Choice k context) : SafeFrom origin (Readv.effect k context choice) := by
  unfold Readv.effect
  repeat' first
    | (apply SafeFrom.effect; exact saved.trans (Pid1Keep.of_quiet (Quiet.offset_after (Quiet.iovecs (by assumption)) context.openFilePresent _)))
    | (apply SafeFrom.effect; exact saved.trans (Pid1Keep.of_quiet (Quiet.iovecs (by assumption))))
    | sfrom_step

private theorem safe_readvFile {origin k : KernelData} {table : FileTable}
    (saved : Pid1Keep origin k) (d : DescriptorContext k table) (space : AddressSpace)
    (vector : BitVec 64) (count : BitVec 32) :
    SafeFrom origin (Readv.executeFile d space vector count) := by
  unfold Readv.executeFile ReadIovecRegularContext.checkDestination
  repeat' first
    | with_reducible apply safe_readvEffect saved
    | with_reducible apply SafeFrom.of_safe (safe_deviceGap ..)
    | with_reducible apply SafeFrom.of_safe (safe_gapOnDirect ..)
    | with_reducible apply SafeFrom.of_safe (safe_immutableRefusal ..)
    | with_reducible apply SafeFrom.of_safe (safe_iovecsAccess ..)
    | with_reducible apply SafeFrom.of_safe (safe_readvChoice ..)
    | sfrom_step

private theorem safe_writeEffect {k : KernelData} {table : FileTable}
    (context : Write.FileTarget.Context k table) (choice : Write.FileTarget.Choice k context) :
    Quiet k (Write.effect k (.file context) choice).kernel := by
  unfold Write.effect
  dsimp only
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Files.Write.Targets `LinuxUser.Syscalls.Files.Write.FileTarget.effect))))
  repeat' (try dsimp only [Effect.returning]) <;> first
    | exact Quiet.refl _
    | exact Quiet.removePrivileges ..
    | exact Quiet.offset_after (Quiet.written ..) context.openFilePresent _
    | exact Quiet.written ..
    | split

set_option maxHeartbeats 2000000 in
private theorem safe_writeFile {origin k : KernelData} {table : FileTable}
    (saved : Pid1Keep origin k) (d : DescriptorContext k table) (space : AddressSpace)
    (buffer count : BitVec 64) : SafeEnds origin (Write.executeFile d space buffer count) := by
  unfold Write.executeFile WriteKnownContext.refusal? requireUnsealedWrite
  repeat' first
    | with_reducible refine SafeEnds.returning ?_
    | (apply SafeFrom.effect; exact saved.trans (Pid1Keep.of_quiet (safe_writeEffect ..)))
    | (with_reducible apply safe_writeRefusal saved; intro n; exact Safe.access ..)
    | with_reducible apply SafeFrom.of_safe (safe_deviceGap ..)
    | with_reducible apply SafeFrom.of_safe (safe_gapOnDirect ..)
    | with_reducible apply SafeFrom.of_safe (safe_immutableRefusal ..)
    | with_reducible apply SafeFrom.of_safe (safe_limitRefusal ..)
    | with_reducible apply SafeFrom.of_safe (safe_writeChoice ..)
    | sends_step
    | sfrom_step

private theorem safe_writevChoice {k : KernelData} {table : FileTable}
    (context : Writev.FileTarget.Context k table) :
    Safe (Writev.Choice.read k (.file context)) := by
  unfold Writev.Choice.read Writev.FileTarget.Choice.read
  show Safe (α := Writev.FileTarget.Choice k context) _
  repeat' first | with_reducible apply safe_writeError | safe_step

private theorem safe_writevEffect {k : KernelData} {table : FileTable}
    (context : Writev.FileTarget.Context k table) (choice : Writev.FileTarget.Choice k context) :
    Quiet k (Writev.effect k (.file context) choice).kernel := by
  unfold Writev.effect
  dsimp only
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Files.Writev.Targets `LinuxUser.Syscalls.Files.Writev.FileTarget.effect))))
  repeat' (try dsimp only [Effect.returning]) <;> first
    | exact Quiet.refl _
    | exact Quiet.removePrivileges ..
    | exact Quiet.offset_after (Quiet.written ..) context.openFilePresent _
    | exact Quiet.written ..
    | split

set_option maxHeartbeats 2000000 in
private theorem safe_writevFile {origin k : KernelData} {table : FileTable}
    (saved : Pid1Keep origin k) (d : DescriptorContext k table) (space : AddressSpace)
    (vector : BitVec 64) (count : BitVec 32) :
    SafeFrom origin (Writev.executeFile d space vector count) := by
  unfold Writev.executeFile WriteIovecKnownContext.refusal? requireUnsealedWrite
  repeat' first
    | (apply SafeFrom.effect; exact saved.trans (Pid1Keep.of_quiet (safe_writevEffect ..)))
    | (with_reducible apply safe_writeRefusal saved; intro n; exact safe_iovecsAccess ..)
    | with_reducible apply SafeFrom.of_safe (safe_deviceGap ..)
    | with_reducible apply SafeFrom.of_safe (safe_gapOnDirect ..)
    | with_reducible apply SafeFrom.of_safe (safe_immutableRefusal ..)
    | with_reducible apply SafeFrom.of_safe (safe_limitRefusal ..)
    | with_reducible apply SafeFrom.of_safe (safe_writevChoice ..)
    | sfrom_step

private theorem safe_socketReceive {origin : KernelData} (iter : SocketTransfer)
    (addressed : Bool) {ctx last : Context} {out : Outcome}
    (hc : ChildCtx origin) (sockets : OnlyVsockSockets ctx.kernel)
    (prior : Pid1Keep origin ctx.kernel)
    (ran : (Socket.Transfer.receive iter addressed).run ctx = .ok (out, last)) :
    Pid1Keep origin last.kernel ∧ NoSignalRestore out := by
  unfold Socket.Transfer.receive at ran
  obtain ⟨⟨id, sock⟩, mid, held, tail⟩ := run_bind_ok ran
  obtain ⟨rfl, st, kind⟩ := Files.held_socket_protocol sockets held
  dsimp only at tail
  try simp only [kind] at tail
  refine (?_ : SafeEnds origin _) hc prior tail
  repeat' first
    | with_reducible exact SafeEnds.of_outcome (safe_vsockReceive ..)
    | sends_step
    | sfrom_step

private theorem safe_socketSend {origin : KernelData} (iter : SocketTransfer)
    (addressed : Bool) {ctx last : Context} {out : Outcome}
    (hc : ChildCtx origin) (sockets : OnlyVsockSockets ctx.kernel)
    (prior : Pid1Keep origin ctx.kernel)
    (ran : (Socket.Transfer.send iter addressed).run ctx = .ok (out, last)) :
    Pid1Keep origin last.kernel ∧ NoSignalRestore out := by
  unfold Socket.Transfer.send at ran
  obtain ⟨⟨id, sock⟩, mid, held, tail⟩ := run_bind_ok ran
  obtain ⟨rfl, st, kind⟩ := Files.held_socket_protocol sockets held
  dsimp only at tail
  try simp only [kind] at tail
  refine (?_ : SafeEnds origin _) hc prior tail
  repeat' first
    | with_reducible exact SafeEnds.of_outcome (safe_vsockSend ..)
    | sends_step
    | sfrom_step

private theorem safe_socketVector {origin : KernelData} (file : OpenFileId)
    (flags : BitVec 32) (address : BitVec 64) (count : BitVec 32) (write : Bool)
    {ctx last : Context} {out : Outcome}
    (hc : ChildCtx origin) (sockets : OnlyVsockSockets ctx.kernel)
    (prior : Pid1Keep origin ctx.kernel)
    (ran : (Socket.Transfer.vector file flags address count write).run ctx = .ok (out, last)) :
    Pid1Keep origin last.kernel ∧ NoSignalRestore out := by
  unfold Socket.Transfer.vector at ran
  obtain ⟨imported, mid, read, ran⟩ := run_bind_ok ran
  have same := Walk.Reads.importIovecs _ _ read
  have sockets' : OnlyVsockSockets mid.kernel := by rw [same]; exact sockets
  have prior' : Pid1Keep origin mid.kernel := by rw [same]; exact prior
  cases imported with
  | failed _ => cases ran; exact ⟨prior', fun _ _ => nofun⟩
  | empty => cases ran; exact ⟨prior', fun _ _ => nofun⟩
  | imported iovecs =>
    dsimp only at ran
    try simp only [pure_bind] at ran
    split at ran
    · exact safe_socketSend _ _ hc sockets' prior' ran
    · exact safe_socketReceive _ _ hc sockets' prior' ran

private theorem safe_driverRead {file : DriverFile} {method : TransferRequest → SysM (BitVec 64)}
    (found : file.read? = some method) (req : TransferRequest) : Safe (method req) := by
  cases file <;> simp only [DriverFile.read?] at found <;> cases found
  exact Safe.ret _

private theorem safe_driverWrite {file : DriverFile} {method : TransferRequest → SysM (BitVec 64)}
    (found : file.write? = some method) (req : TransferRequest) : Safe (method req) := by
  cases file <;> simp only [DriverFile.write?] at found <;> cases found
  exact Safe.ret _

private def SafeAtTransfer (body : SysM Outcome) : Prop :=
  ∀ {ctx last out}, ChildCtx ctx.kernel → OnlyVsockSockets ctx.kernel →
    Transfers.CallerTargets ctx.kernel → body.run ctx = .ok (out, last) →
    Pid1Keep ctx.kernel last.kernel ∧ NoSignalRestore out

private theorem SafeAtTransfer.retry {body : SysM Outcome} (h : SafeAtTransfer body) :
    SafeAtTransfer (growingStacks body) := by
  intro ctx next out hc socks targets ran
  unfold growingStacks at ran
  dsimp only [StateT.run] at ran
  generalize fuelEq : ctx.answers.length + 1 = fuel at ran
  generalize stateEq : ctx.kernel = state at ran hc socks targets ⊢
  generalize answersEq : ctx.answers = answers at ran
  clear fuelEq stateEq answersEq
  induction fuel generalizing state answers with
  | zero => contradiction
  | succ fuel ih =>
    conv at ran => lhs; whnf
    split at ran
    · dsimp only at ran
      split at ran
      · obtain ⟨k1, nr⟩ := ih _ ((Pid1Keep.of_quiet (Quiet.grow ..)).ctx hc)
          (by unfold StackGrowth.grow; split <;> exact socks) (targets.grow _ _ _ _ _) _ ran
        exact ⟨(Pid1Keep.of_quiet (Quiet.grow ..)).trans k1, nr⟩
      · contradiction
    · rename_i val mid accepted
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj ran)
      exact h hc socks targets accepted
    · contradiction

private theorem safe_readBody (args : Read.Arguments) : SafeAtTransfer (Read.execute args) := by
  intro ctx last out hc socks targets ran
  unfold Read.execute at ran
  have ran := Transfers.run_get_bind ran; dsimp only at ran
  obtain ⟨table, space, d, mid, found, same, ran⟩ := Transfers.front ran
  have prior : Pid1Keep ctx.kernel mid.kernel := by rw [same]; exact .refl _
  have socks' : OnlyVsockSockets mid.kernel := by rw [same]; exact socks
  cases d with
  | none => cases ran; exact ⟨prior, fun _ _ => nofun⟩
  | some d =>
    dsimp only at ran
    have plain := targets table d.descriptor d.entry d.openFile found d.descriptorPresent d.openFilePresent
    obtain ⟨checked, c1, check, ran⟩ := run_bind_ok ran
    have same' := Transfers.checkedRead _ _ _ _ check
    cases checked with
    | error _ => cases ran; exact ⟨by rw [same']; exact prior, fun _ _ => nofun⟩
    | ok acc =>
      dsimp only at ran
      unfold FileOperations.read at ran
      have prior1 : Pid1Keep ctx.kernel c1.kernel := by rw [same']; exact prior
      have socks1 : OnlyVsockSockets c1.kernel := by rw [same']; exact socks'
      split at ran <;> first
        | exact safe_readFile (.refl _) d space _ _ hc prior1 ran
        | exact (plain.1 _ (by assumption)).elim
        | exact (plain.2.1 _ (by assumption)).elim
        | exact (plain.2.2 _ (by assumption)).elim
        | exact SafeEnds.of_outcome (safe_pipeRead _ _ _ _ _) hc prior1 ran
        | (cases ran; done)
        | skip
      · refine (?_ : SafeEnds ctx.kernel _) hc prior1 ran
        unfold DriverFile.transferGap
        repeat' first
          | with_reducible apply SafeFrom.of_safe (safe_driverRead (by assumption) _)
          | sends_step
          | sfrom_step
      · split at ran
        · cases ran; exact ⟨prior1, fun _ _ => nofun⟩
        · exact safe_socketReceive _ _ hc socks1 prior1 ran

private theorem safe_writeBody (args : Write.Arguments) : SafeAtTransfer (Write.execute args) := by
  intro ctx last out hc socks targets ran
  unfold Write.execute at ran
  have ran := Transfers.run_get_bind ran; dsimp only at ran
  obtain ⟨table, space, d, mid, found, same, ran⟩ := Transfers.front ran
  have prior : Pid1Keep ctx.kernel mid.kernel := by rw [same]; exact .refl _
  have socks' : OnlyVsockSockets mid.kernel := by rw [same]; exact socks
  cases d with
  | none => cases ran; exact ⟨prior, fun _ _ => nofun⟩
  | some d =>
    dsimp only at ran
    have plain := targets table d.descriptor d.entry d.openFile found d.descriptorPresent d.openFilePresent
    obtain ⟨checked, c1, check, ran⟩ := run_bind_ok ran
    have same' := Transfers.checkedWrite _ _ _ _ check
    cases checked with
    | error _ => cases ran; exact ⟨by rw [same']; exact prior, fun _ _ => nofun⟩
    | ok acc =>
      dsimp only at ran
      unfold FileOperations.write at ran
      have prior1 : Pid1Keep ctx.kernel c1.kernel := by rw [same']; exact prior
      have socks1 : OnlyVsockSockets c1.kernel := by rw [same']; exact socks'
      split at ran <;> first
        | exact safe_writeFile (.refl _) d space _ _ hc prior1 ran
        | exact (plain.1 _ (by assumption)).elim
        | exact (plain.2.1 _ (by assumption)).elim
        | exact SafeEnds.of_outcome (safe_pipeWrite _ _ _ _ _) hc prior1 ran
        | exact safe_socketSend _ _ hc socks1 prior1 ran
        | (cases ran; done)
        | skip
      · refine (?_ : SafeEnds ctx.kernel _) hc prior1 ran
        unfold DriverFile.transferGap
        repeat' first
          | with_reducible apply SafeFrom.of_safe (safe_driverWrite (by assumption) _)
          | sends_step
          | sfrom_step

private theorem safe_readvBody (args : Readv.Arguments) : SafeAtTransfer (Readv.execute args) := by
  intro ctx last out hc socks targets ran
  unfold Readv.execute at ran
  have ran := Transfers.run_get_bind ran; dsimp only at ran
  obtain ⟨table, space, d, mid, found, same, ran⟩ := Transfers.front ran
  have prior : Pid1Keep ctx.kernel mid.kernel := by rw [same]; exact .refl _
  have socks' : OnlyVsockSockets mid.kernel := by rw [same]; exact socks
  cases d with
  | none => cases ran; exact ⟨prior, fun _ _ => nofun⟩
  | some d =>
    dsimp only at ran
    obtain ⟨checked, c1, check, ran⟩ := run_bind_ok ran
    have same' := Transfers.checkedReadVector _ _ check
    cases checked with
    | error _ => cases ran; exact ⟨by rw [same']; exact prior, fun _ _ => nofun⟩
    | ok _ =>
      dsimp only at ran
      unfold FileOperations.readv at ran
      have prior1 : Pid1Keep ctx.kernel c1.kernel := by rw [same']; exact prior
      have socks1 : OnlyVsockSockets c1.kernel := by rw [same']; exact socks'
      split at ran <;> first
        | exact SafeEnds.returning (safe_readvFile (.refl _) d space _ _) hc prior1 ran
        | exact SafeEnds.of_outcome (safe_pipeVector _ _ _ _ _ _) hc prior1 ran
        | exact safe_socketVector _ _ _ _ _ hc socks1 prior1 ran
        | (cases ran; done)
        | skip
      · refine (?_ : SafeEnds ctx.kernel _) hc prior1 ran
        unfold DriverFile.transferGap
        repeat' first
          | with_reducible apply SafeFrom.of_safe (safe_driverRead (by assumption) _)
          | sends_step
          | sfrom_step

private theorem safe_writevBody (args : Writev.Arguments) : SafeAtTransfer (Writev.execute args) := by
  intro ctx last out hc socks targets ran
  unfold Writev.execute at ran
  have ran := Transfers.run_get_bind ran; dsimp only at ran
  obtain ⟨table, space, d, mid, found, same, ran⟩ := Transfers.front ran
  have prior : Pid1Keep ctx.kernel mid.kernel := by rw [same]; exact .refl _
  have socks' : OnlyVsockSockets mid.kernel := by rw [same]; exact socks
  cases d with
  | none => cases ran; exact ⟨prior, fun _ _ => nofun⟩
  | some d =>
    dsimp only at ran
    have plain := targets table d.descriptor d.entry d.openFile found d.descriptorPresent d.openFilePresent
    obtain ⟨checked, c1, check, ran⟩ := run_bind_ok ran
    have same' := Transfers.checkedWriteVector _ _ check
    cases checked with
    | error _ => cases ran; exact ⟨by rw [same']; exact prior, fun _ _ => nofun⟩
    | ok acc =>
      dsimp only at ran
      unfold FileOperations.writev at ran
      have prior1 : Pid1Keep ctx.kernel c1.kernel := by rw [same']; exact prior
      have socks1 : OnlyVsockSockets c1.kernel := by rw [same']; exact socks'
      split at ran <;> first
        | exact SafeEnds.returning (safe_writevFile (.refl _) d space _ _) hc prior1 ran
        | exact (plain.1 _ (by assumption)).elim
        | exact SafeEnds.of_outcome (safe_pipeVector _ _ _ _ _ _) hc prior1 ran
        | exact safe_socketVector _ _ _ _ _ hc socks1 prior1 ran
        | (cases ran; done)
        | skip
      · refine (?_ : SafeEnds ctx.kernel _) hc prior1 ran
        unfold DriverFile.transferGap
        repeat' first
          | with_reducible apply SafeFrom.of_safe (safe_driverWrite (by assumption) _)
          | sends_step
          | sfrom_step

end TransfersSafe

/-! ## Remaining child syscalls (`2, 3, 8, 9, 10, 11, 12, 16, 33, 34, 59, 117, 119, 158, 218, 231, 302`) -/

private theorem safe_dispatch_raw {k : KernelData} {nr : BitVec 64} {raw answers cpu result}
    {handler : Handler} (which : catalog.lookup nr = some handler) (hc : ChildCtx k)
    (body : ∀ {last out}, (handler raw).run { kernel := k, answers := answers, cpu := cpu } = .ok (out, last) →
      Pid1Keep k last.kernel ∧ NoSignalRestore out)
    (done : Syscalls.execute k nr raw answers cpu = .ok result) :
    Pid1Keep k result.kernel ∧ NoSignalRestore result.outcome := by
  unfold Syscalls.execute at done
  rw [which] at done
  unfold runOutcome at done
  dsimp only at done
  cases eq : (withDriverReleaseOnReturn (handler raw)).run
      { kernel := k, answers := answers, cpu := cpu } with
  | error stop => rw [eq] at done; cases done
  | ok pair =>
    obtain ⟨out, ctx⟩ := pair
    rw [eq] at done
    have shape : result.kernel = ctx.kernel ∧ result.outcome = out := by
      rw [show ∀ (x : Outcome × Context) (f : Outcome × Context → Except Stop Result),
        (Except.ok x >>= f) = f x from fun _ _ => rfl] at done
      dsimp only at done
      split at done
      · first | cases done | simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at done
      · cases done; exact ⟨rfl, rfl⟩
    rw [shape.1, shape.2]
    unfold withDriverReleaseOnReturn at eq
    obtain ⟨o, mid, r1, r2⟩ := run_bind_ok eq
    obtain ⟨k1, nr⟩ := body r1
    dsimp only at r2
    split at r2
    · obtain ⟨tk, c1, gt, r3⟩ := run_bind_ok r2
      have eq1 := Walk.Reads.task gt
      obtain ⟨_, c2, dr, r4⟩ := run_bind_ok r3
      cases r4
      have k2 := Safe.driver tk.space (by rw [eq1]; exact k1.ctx hc) dr
      exact ⟨k1.trans (eq1 ▸ k2), nr⟩
    · cases r2
      exact ⟨k1, nr⟩

private theorem safe_open {k raw answers cpu r} (hc : ChildCtx k)
    (ran : Syscalls.execute k 2 raw answers cpu = .ok r) :
    Pid1Keep k r.kernel ∧ NoSignalRestore r.outcome := by
  refine safe_dispatch_raw (handler := Handler.returning fun raw =>
      growingStacks (LinuxUser.Syscalls.Files.Open.execute (LinuxUser.Syscalls.Files.Open.Arguments.decode raw))) rfl hc
    (fun body => ?_) ran
  obtain ⟨v, inner, good⟩ := Walk.returning_run body
  refine ⟨?_, good.1⟩
  refine Safe.growing (body := LinuxUser.Syscalls.Files.Open.execute (LinuxUser.Syscalls.Files.Open.Arguments.decode raw))
    (fun {ctx last val} _ run => ?_) hc inner
  obtain ⟨rs, ch, _, eqK, _⟩ :=
    Files.open_run_effect (request := (LinuxUser.Syscalls.Files.Open.Arguments.decode raw).toRequest) run
  rw [eqK]
  rcases Opens.effect_shape ch with q | ⟨mid, fd, target, q, eq⟩
  · exact Pid1Keep.of_quiet q
  · rw [eq]; exact (Pid1Keep.of_quiet q).trans Pid1Keep.same

/-- `Pid1Keep.releaseOpenFileChecked` now takes the event-free `= .ok u`; the close and dup2 walks
still give the event-carrying `releaseOpenFileCheckedE`. -/
private theorem keep_checkedE {k u : KernelData} {file : OpenFileId} {es : List Event}
    (ok : k.releaseOpenFileCheckedE file = .ok (u, es)) : Pid1Keep k u := by
  obtain ⟨-, rfl, -⟩ := KernelData.releaseOpenFileCheckedE_ok ok
  exact Pid1Keep.releaseOpenFile k file

private theorem safe_close {k raw answers cpu r} (hc : ChildCtx k)
    (ran : Syscalls.execute k 3 raw answers cpu = .ok r) :
    Pid1Keep k r.kernel ∧ NoSignalRestore r.outcome := by
  refine safe_dispatch_raw (handler := Handler.returning fun raw =>
      LinuxUser.Syscalls.Files.Close.execute (LinuxUser.Syscalls.Files.Close.Arguments.decode raw)) rfl hc
    (fun body => ?_) ran
  obtain ⟨v, inner, good⟩ := Walk.returning_run body
  refine ⟨?_, good.1⟩
  rcases Files.close_run_release _ inner with same | ⟨table, fd, file, es, released⟩
  · rw [same]; exact .refl _
  · exact (Pid1Keep.same : Pid1Keep k (k.modifyFileTable table (·.erase fd))).trans
      (keep_checkedE released)

private theorem safe_dup2 {k raw answers cpu r} (hc : ChildCtx k)
    (ran : Syscalls.execute k 33 raw answers cpu = .ok r) :
    Pid1Keep k r.kernel ∧ NoSignalRestore r.outcome := by
  refine safe_dispatch_raw (handler := Handler.returning fun raw =>
      LinuxUser.Syscalls.Files.Dup2.execute (LinuxUser.Syscalls.Files.Dup2.Arguments.decode raw)) rfl hc
    (fun body => ?_) ran
  obtain ⟨v, inner, good⟩ := Walk.returning_run body
  refine ⟨?_, good.1⟩
  rcases Installs.dup2_run _ inner with same | ⟨_, caller, _, _, _, _, placed | ⟨_, _, released⟩⟩
  · rw [same]; exact .refl _
  · rw [placed]; exact Pid1Keep.same
  · exact (Pid1Keep.same : Pid1Keep k (k.modifyFileTable caller.fileTable _)).trans
      (keep_checkedE released)

private theorem safe_nsmIoctl (cmd addr : BitVec 64) : Safe (Nsm.ioctl cmd addr) := by
  unfold Nsm.ioctl
  repeat' first
    | (with_reducible exact Safe.updateSame _)
    | (unfold Nsm.Choice.read)
    | safe_step

private theorem safe_ioctl {k raw answers cpu r} (hc : ChildCtx k)
    (site : Transfers.IoctlSite (raw.arg1.setWidth 32).toNat k)
    (ran : Syscalls.execute k 16 raw answers cpu = .ok r) :
    Pid1Keep k r.kernel ∧ NoSignalRestore r.outcome := by
  refine safe_dispatch_raw (handler := fun raw => growingStacks
      (Ioctl.execute (Ioctl.Arguments.decode raw))) rfl hc (fun body => ?_) ran
  have go : ∀ {ctx last out}, ChildCtx ctx.kernel →
      Transfers.IoctlSite (raw.arg1.setWidth 32).toNat ctx.kernel →
      (growingStacks (Ioctl.execute (Ioctl.Arguments.decode raw))).run ctx = .ok (out, last) →
      Pid1Keep ctx.kernel last.kernel ∧ NoSignalRestore out := by
    intro ctx last out hc0 site0 run
    unfold growingStacks at run
    dsimp only [StateT.run] at run
    generalize fuelEq : ctx.answers.length + 1 = fuel at run
    generalize stateEq : ctx.kernel = state at run hc0 site0 ⊢
    generalize answersEq : ctx.answers = answers at run
    clear fuelEq stateEq answersEq
    induction fuel generalizing state answers with
    | zero => contradiction
    | succ fuel ih =>
      conv at run => lhs; whnf
      split at run
      · dsimp only at run
        split at run
        · obtain ⟨k1, nr⟩ := ih _ ((Pid1Keep.of_quiet (Quiet.grow ..)).ctx hc0) (site0.grow _ _ _ _ _) _ run
          exact ⟨(Pid1Keep.of_quiet (Quiet.grow ..)).trans k1, nr⟩
        · contradiction
      · rename_i val mid accepted
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj run)
        obtain ⟨v, rfl, same | ⟨c, before, nsmRan⟩⟩ := Transfers.ioctl_result _ site0 accepted
        · rw [same]; exact ⟨.refl _, fun _ _ => nofun⟩
        · have kNsm := safe_nsmIoctl _ _ (by rw [before]; exact hc0) nsmRan
          rw [before] at kNsm
          exact ⟨kNsm, fun _ _ => nofun⟩
      · contradiction
  exact go hc site body

private theorem safe_pause {k raw answers cpu r} (hc : ChildCtx k)
    (ran : Syscalls.execute k 34 raw answers cpu = .ok r) :
    Pid1Keep k r.kernel ∧ NoSignalRestore r.outcome :=
  SafeOutcome.dispatch (handler := fun _ => Pause.execute) rfl hc (SafeOutcome.block .pause) ran

set_option maxHeartbeats 1000000 in
private theorem safe_setresid (kind : Setresid.Kind) (raw : RawArguments) :
    Safe (Setresid.execute kind raw) := by
  unfold Setresid.execute
  cases kind <;> dsimp only <;> repeat' first
    | with_reducible exact Safe.modifyCurrentTask _ (fun _ => rfl)
    | (unfold peekError? peekAnswer?)
    | safe_step

private theorem safe_setresuid {k raw answers cpu r} (hc : ChildCtx k)
    (ran : Syscalls.execute k 117 raw answers cpu = .ok r) :
    Pid1Keep k r.kernel ∧ NoSignalRestore r.outcome :=
  SafeOutcome.dispatch (handler := Handler.returning fun raw => Setresid.execute .user raw) rfl hc
    (SafeOutcome.of_returning (safe_setresid .user raw)) ran

private theorem safe_setresgid {k raw answers cpu r} (hc : ChildCtx k)
    (ran : Syscalls.execute k 119 raw answers cpu = .ok r) :
    Pid1Keep k r.kernel ∧ NoSignalRestore r.outcome :=
  SafeOutcome.dispatch (handler := Handler.returning fun raw => Setresid.execute .group raw) rfl hc
    (SafeOutcome.of_returning (safe_setresid .group raw)) ran

private theorem safe_setTidAddress {k raw answers cpu r} (hc : ChildCtx k)
    (ran : Syscalls.execute k 218 raw answers cpu = .ok r) :
    Pid1Keep k r.kernel ∧ NoSignalRestore r.outcome :=
  SafeOutcome.dispatch (handler := Handler.returning fun raw => SetTidAddress.execute raw.arg1) rfl hc
    (SafeOutcome.of_returning (by
      unfold SetTidAddress.execute
      repeat' first
        | with_reducible exact Safe.modifyCurrentTask _ (fun _ => rfl)
        | safe_step)) ran

private theorem safe_putUser (addr val : BitVec 64) : Safe (Syscalls.putUser addr val) := by
  apply SafeFrom.safe
  intro k _
  unfold Syscalls.putUser
  repeat' first
    | (apply SafeFrom.set; exact Pid1Keep.trans (by assumption) (Pid1Keep.of_quiet (Quiet.copy (by assumption))))
    | with_reducible apply SafeFrom.of_safe (Safe.failStore ..)
    | sfrom_step

private theorem safe_archStore (addr val : BitVec 64) : Safe (ArchPrctl.store addr val) := by
  unfold ArchPrctl.store
  repeat' first
    | with_reducible apply safe_putUser
    | (unfold ArchPrctl.StoreChoice.read)
    | (unfold noAnswerLeft)
    | safe_step

private theorem safe_archShstk (opt : BitVec 32) (feat : BitVec 64) :
    Safe (ArchPrctl.shstkPrctl opt feat) := by
  unfold ArchPrctl.shstkPrctl
  repeat' first
    | with_reducible apply safe_archStore
    | with_reducible exact Safe.modifyCurrentTask _ (fun _ => rfl)
    | safe_step

private theorem safe_archPrctl {k raw answers cpu r} (hc : ChildCtx k)
    (ran : Syscalls.execute k 158 raw answers cpu = .ok r) :
    Pid1Keep k r.kernel ∧ NoSignalRestore r.outcome := by
  refine SafeOutcome.dispatch
    (handler := Handler.returning fun raw =>
      growingStacks (ArchPrctl.execute (raw.arg1.setWidth 32) raw.arg2)) rfl hc
    (SafeOutcome.of_returning (Safe.growing ?_)) ran
  unfold ArchPrctl.execute ArchPrctl.getBase getEntryContext getSyscallEntry
  repeat' first
    | with_reducible apply Safe.modifyEntryContext
    | with_reducible apply safe_archStore
    | with_reducible apply safe_archShstk
    | safe_step

private theorem safe_limitChoice (args target newRead) :
    Safe (Prlimit64.Choice.read args target newRead) := by
  unfold LinuxUser.Syscalls.Prlimit64.Choice.read
  repeat' safe_step

private theorem safe_storePair {k u : KernelData} (frame : Pid1Keep k u) (addr pair count) :
    SafeFrom k (Prlimit64.storePair u addr pair count) := by
  unfold Prlimit64.storePair
  repeat' first
    | (apply SafeFrom.set; exact frame)
    | with_reducible apply SafeFrom.of_safe (Safe.writeBytesWithCount ..)
    | (apply SafeFrom.effect; exact frame)
    | (apply SafeFrom.effect; exact frame.trans (Pid1Keep.of_quiet (Quiet.copy (by assumption))))
    | sfrom_step

set_option maxHeartbeats 800000 in
private theorem safe_prlimit64 {k raw answers cpu r} (hc : ChildCtx k)
    (ran : Syscalls.execute k 302 raw answers cpu = .ok r) :
    Pid1Keep k r.kernel ∧ NoSignalRestore r.outcome := by
  refine SafeOutcome.dispatch
    (handler := Handler.returning fun raw =>
      growingStacks (Prlimit64.execute (Prlimit64.Arguments.decode raw))) rfl hc
    (SafeOutcome.of_returning (Safe.growing ?_)) ran
  apply SafeFrom.safe
  intro origin _
  unfold Prlimit64.execute
  repeat' first
    | (apply SafeFrom.effect
       first | assumption | exact Pid1Keep.trans (by assumption) (Pid1Keep.modifyProcess _ _ _ (fun _ => rfl)))
    | (apply safe_storePair
       first | assumption | exact Pid1Keep.trans (by assumption) (Pid1Keep.modifyProcess _ _ _ (fun _ => rfl)))
    | with_reducible apply SafeFrom.of_safe (safe_limitChoice ..)
    | sfrom_step

private theorem safe_rangeChoice (n errs) : Safe (Memory.RangeChoice.read n errs) := by
  unfold Memory.RangeChoice.read; repeat' safe_step

private theorem safe_unmapChoice (sp args) : Safe (Memory.Munmap.Choice.read sp args) := by
  unfold Memory.Munmap.Choice.read; repeat' safe_step

private theorem safe_protectEffect (k sid sp args ch) :
    Quiet k (Memory.Mprotect.effect k sid sp args ch).kernel := by
  unfold Memory.Mprotect.effect Memory.Mprotect.protect
  repeat' first
    | exact Quiet.refl _
    | (dsimp only [Effect.returning]
       first
         | exact Quiet.refl _
         | exact Quiet.protectPages ..
         | exact (Quiet.protectPages ..).trans (Quiet.splitRange ..))
    | split

private theorem safe_unmapEffect {sp} (k sid args) (ch : Memory.Munmap.Choice sp args) :
    Quiet k (Memory.Munmap.effect k sid args ch).kernel := by
  cases ch <;> cases valid : Memory.Munmap.valid args <;>
    simp only [Memory.Munmap.effect, valid, Bool.false_eq_true, ite_false, ite_true, Effect.returning] <;>
    first | exact Quiet.refl _ | exact Quiet.splitRange .. | exact Quiet.unmapPages ..

private theorem safe_mprotect {k raw answers cpu r} (hc : ChildCtx k)
    (ran : Syscalls.execute k 10 raw answers cpu = .ok r) :
    Pid1Keep k r.kernel ∧ NoSignalRestore r.outcome := by
  refine SafeOutcome.dispatch
    (handler := Handler.returning fun a => Memory.Mprotect.execute (Memory.Mprotect.Arguments.decode a))
    rfl hc (SafeOutcome.of_returning ?_) ran
  apply SafeFrom.safe; intro origin _
  unfold Memory.Mprotect.execute
  repeat' first
    | (apply SafeFrom.effect; exact Pid1Keep.trans (by assumption) (Pid1Keep.of_quiet (safe_protectEffect ..)))
    | with_reducible apply SafeFrom.of_safe (safe_rangeChoice ..)
    | sfrom_step

private theorem safe_munmap {k raw answers cpu r} (hc : ChildCtx k)
    (ran : Syscalls.execute k 11 raw answers cpu = .ok r) :
    Pid1Keep k r.kernel ∧ NoSignalRestore r.outcome := by
  refine SafeOutcome.dispatch
    (handler := Handler.returning fun a => Memory.Munmap.execute (Memory.Munmap.Arguments.decode a))
    rfl hc (SafeOutcome.of_returning ?_) ran
  apply SafeFrom.safe; intro origin _
  unfold Memory.Munmap.execute
  repeat' first
    | (apply SafeFrom.effect; exact Pid1Keep.trans (by assumption) (Pid1Keep.of_quiet (safe_unmapEffect ..)))
    | with_reducible apply SafeFrom.of_safe (safe_unmapChoice ..)
    | sfrom_step

private theorem safe_brkChoice (unresolved crosses) :
    Safe (Memory.Brk.Choice.read unresolved crosses) := by
  unfold Memory.Brk.Choice.read
  repeat' safe_step

set_option maxHeartbeats 2000000 in
private theorem safe_brk {k raw answers cpu r} (hc : ChildCtx k)
    (ran : Syscalls.execute k 12 raw answers cpu = .ok r) :
    Pid1Keep k r.kernel ∧ NoSignalRestore r.outcome := by
  refine SafeOutcome.dispatch
    (handler := Handler.returning fun a => Memory.Brk.execute (Memory.Brk.Arguments.decode a))
    rfl hc (SafeOutcome.of_returning ?_) ran
  unfold Memory.Brk.execute
  repeat' first
    | with_reducible apply safe_brkChoice
    | (apply Safe.update; intro _ _
       first
         | exact Pid1Keep.of_quiet (Quiet.splitRange ..)
         | exact Pid1Keep.of_quiet (Quiet.unmapPages ..)
         | exact Pid1Keep.of_quiet (Quiet.mapFreshPages ..)
         | exact Pid1Keep.of_quiet (Quiet.modifySpace _ _ _ (fun _ => rfl)))
    | safe_step

/-! ### `lseek` (8) -/

private theorem safe_seekOffset {origin k : KernelData} {table : FileTable}
    (desc : LinuxUser.Syscalls.Files.DescriptorContext k table) (n : Nat)
    (saved : Pid1Keep origin k) :
    SafeFrom origin (applyEffect
      ((privconst% LinuxUser.Syscalls.Files.Lseek LinuxUser.Syscalls.Files.Lseek.seekResult)
        k desc n)) :=
  SafeFrom.effect _ (saved.trans (Pid1Keep.of_quiet (Quiet.offset desc n)))

private theorem safe_seekBasic {origin k : KernelData} {table : FileTable}
    (desc : LinuxUser.Syscalls.Files.DescriptorContext k table) (bounds base disp)
    (saved : Pid1Keep origin k) :
    SafeFrom origin ((privconst% LinuxUser.Syscalls.Files.Lseek
      LinuxUser.Syscalls.Files.Lseek.seekBasic) k desc bounds base disp) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Files.Lseek `LinuxUser.Syscalls.Files.Lseek.seekBasic))))
  repeat' first | exact safe_seekOffset desc _ saved | exact SafeFrom.effect _ saved | sfrom_step

private theorem safe_seekRoute {k : KernelData} {table : FileTable}
    (desc : LinuxUser.Syscalls.Files.DescriptorContext k table) {op}
    (method : LinuxUser.Syscalls.Files.FileOperations.llseekRoute desc = .method op) : Safe op := by
  unfold LinuxUser.Syscalls.Files.FileOperations.llseekRoute at method
  split at method <;> try contradiction
  · cases method; unfold DriverFile.llseek; repeat' safe_step
  · split at method <;> contradiction

private theorem safe_seekChoice {table} (k : KernelData)
    (ctx : LinuxUser.Syscalls.Files.Lseek.SearchContext k table) (w) :
    Safe (LinuxUser.Syscalls.Files.Lseek.Choice.read k ctx w) := by
  cases w <;> unfold LinuxUser.Syscalls.Files.Lseek.Choice.read
  · run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Files.Lseek `LinuxUser.Syscalls.Files.Lseek.Choice.readData))))
    repeat' safe_step
  · run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Files.Lseek `LinuxUser.Syscalls.Files.Lseek.Choice.readHole))))
    repeat' safe_step

private theorem safe_searchEffect {origin k : KernelData} {table}
    (ctx : LinuxUser.Syscalls.Files.Lseek.SearchContext k table) {w}
    (c : LinuxUser.Syscalls.Files.Lseek.Choice k ctx w) (saved : Pid1Keep origin k) :
    SafeFrom origin (applyEffect (LinuxUser.Syscalls.Files.Lseek.effect k ctx c)) := by
  cases c <;> first
    | exact SafeFrom.effect _ saved
    | exact safe_seekOffset ctx.toFileContext.toDescriptorContext _ saved

private theorem safe_seekSearch {origin k : KernelData} {table}
    (file : LinuxUser.Syscalls.Files.FileContext k table) (args w) (saved : Pid1Keep origin k) :
    SafeFrom origin ((privconst% LinuxUser.Syscalls.Files.Lseek
      LinuxUser.Syscalls.Files.Lseek.executeSearch) k file args w) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Files.Lseek `LinuxUser.Syscalls.Files.Lseek.executeSearch))))
  unfold LinuxUser.Syscalls.Files.deviceNodeGap
  repeat' first
    | with_reducible apply SafeFrom.of_safe (safe_seekChoice _ _ _)
    | exact safe_searchEffect _ _ saved
    | sfrom_step

set_option maxHeartbeats 2000000 in
private theorem safe_lseek {k raw answers cpu r} (hc : ChildCtx k)
    (ran : Syscalls.execute k 8 raw answers cpu = .ok r) :
    Pid1Keep k r.kernel ∧ NoSignalRestore r.outcome := by
  refine SafeOutcome.dispatch
    (handler := Handler.returning fun raw =>
      LinuxUser.Syscalls.Files.Lseek.execute (LinuxUser.Syscalls.Files.Lseek.Arguments.decode raw))
    rfl hc (SafeOutcome.of_returning ?_) ran
  apply SafeFrom.safe; intro origin _
  unfold LinuxUser.Syscalls.Files.Lseek.execute LinuxUser.Syscalls.Files.deviceNodeGap
  repeat' first
    | (rename_i method; exact SafeFrom.of_safe (safe_seekRoute _ method))
    | with_reducible apply SafeFrom.of_safe (safe_deviceGap ..)
    | with_reducible apply safe_seekSearch _ _ _ (by assumption)
    | with_reducible apply safe_seekBasic _ _ _ _ (by assumption)
    | with_reducible apply safe_seekOffset _ _ (by assumption)
    | exact SafeFrom.effect _ (by assumption)
    | sfrom_step

/-! ### `mmap` (9) -/

section MmapSafe
open LinuxUser.Syscalls.Memory.Mmap

private theorem safe_fileInstall (k sid args file addr writable populated) :
    Quiet k (installFile k sid args file addr writable populated).kernel := by
  unfold installFile mapFilePages
  exact ((Quiet.modifySpace _ _ _ (fun space => Quiet.mapRegion_executable space _ _ _)).trans
    (Handlers.syncFile _ _)).trans (Quiet.cow_pages _ _ _ _)

private theorem safe_anonymousEffect (k sid space args)
    (ch : Choice space k.placementFloor args (Form.ofAnonymous args)) :
    Quiet k (effect k sid space args ch).kernel := by
  unfold effect
  split
  · exact .refl _
  · cases ch <;> simp only [Choice.resolve, install, Effect.returning] <;>
      repeat' first
        | exact Quiet.refl _
        | exact Quiet.splitRange ..
        | exact Quiet.unmapPages ..
        | exact Quiet.mapFreshPages ..
        | split

private theorem safe_mmapChoice (sp minAddr args form) : Safe (Choice.read sp minAddr args form) := by
  unfold Choice.read; repeat' safe_step

private theorem safe_failedSelection (k : KernelData) (sid : AddressSpaceId) (sp : AddressSpace)
    (args : Arguments) (src : Source)
    (ch : Choice sp k.placementFloor args (Form.ofFile args src.waits (src.preUnmapRefused sp k.capMmapFloor args))) {failure}
    (bad : selectFile k sid sp args src ch = .error failure) : Quiet k failure.kernel := by
  cases src <;> cases ch <;> simp only [selectFile, Choice.resolve] at bad
  all_goals repeat' first
    | contradiction
    | (cases bad; dsimp only [Effect.returning]
       repeat' first | exact Quiet.refl _ | exact Quiet.splitRange .. | exact Quiet.unmapPages .. | split)
    | split at bad

private theorem safe_mmapSource (k tab args) : Safe (Source.resolve k tab args) := by
  unfold Source.resolve
  repeat' first | (rintro _ _ _ _ ⟨⟩ <;> exact .refl _) | safe_step

private theorem safe_population (args limit) : Safe (PopulatedCount.read args limit) := by
  intro ctx last v hc ran
  unfold PopulatedCount.read at ran
  cases pop : populatesCopies args <;>
    simp only [pop, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at ran
  · cases ran; exact .refl _
  · obtain ⟨a, mid, got, tail⟩ := run_bind_ok ran
    have kept := Safe.answer hc got
    cases a <;> try (cases tail; done)
    rename_i pages
    simp only [PopulatedCount] at tail
    try dsimp only at tail
    by_cases ok : pages ≤ limit
    · with_unfolding_all rw [dite_eq_left ok] at tail; cases tail; exact kept
    · with_unfolding_all rw [dite_eq_right ok] at tail; cases tail

set_option maxHeartbeats 1000000 in
private theorem safe_fileBody (args) : Safe (executeFile args) := by
  apply SafeFrom.safe; intro origin _
  unfold executeFile
  -- lean-x86 opens `executeFile` with a `fileSupported` check (as in Procs.MmapCall).
  cases sup : fileSupported args <;>
    simp only [sup, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_false, ite_true]
  all_goals repeat' first
    | (apply SafeFrom.effect; assumption)
    | (apply SafeFrom.effect; exact Pid1Keep.trans (by assumption) (Pid1Keep.of_quiet (safe_fileInstall ..)))
    | (apply SafeFrom.effect; exact Pid1Keep.trans (by assumption) (Pid1Keep.of_quiet (safe_failedSelection _ _ _ _ _ _ (by assumption))))
    | with_reducible apply SafeFrom.of_safe (safe_mmapSource ..)
    | with_reducible apply SafeFrom.of_safe (safe_population ..)
    | with_reducible apply SafeFrom.of_safe (safe_mmapChoice ..)
    | sfrom_step

private theorem safe_failedDriver (k sid sp args) {minimum} (ch : Choice sp minimum args .driver)
    (test : Nat → Option Errno) {e} (bad : ch.resolve k sid test Except.error Except.ok = .error e) :
    Quiet k e.kernel := by
  cases ch <;> simp only [Choice.resolve] at bad
  all_goals repeat' first
    | contradiction
    | (cases bad; dsimp only [Effect.returning]
       repeat' first | exact Quiet.refl _ | exact Quiet.splitRange .. | exact Quiet.unmapPages .. | split)
    | split at bad

private theorem safe_withoutDriver {origin k : KernelData} {tab} (args)
    (d : LinuxUser.Syscalls.Files.DescriptorContext k tab) (saved : Pid1Keep origin k) :
    SafeFrom origin (executeDriverWithoutMmap args d) := by
  have result (sid sp) {minimum} (ch : Choice sp minimum args .driver) (test : Nat → Option Errno) :
      Quiet k (ch.resolve k sid test id (fun _ => .returning Errno.ENODEV.result k)).kernel := by
    cases ch <;> simp only [Choice.resolve, id_eq, Effect.returning] <;>
      repeat' first | exact Quiet.refl _ | exact Quiet.splitRange .. | exact Quiet.unmapPages .. | split
  unfold executeDriverWithoutMmap
  repeat' first
    | (apply SafeFrom.effect; exact saved)
    | (apply SafeFrom.effect; exact saved.trans (Pid1Keep.of_quiet (result ..)))
    | with_reducible apply SafeFrom.of_safe (safe_mmapChoice ..)
    | sfrom_step

private theorem safe_driverMap (args opened noExec mapping) :
    Safe (executeDriverMapping args opened noExec mapping) := by
  apply SafeFrom.safe; intro origin _
  have install (k : KernelData) (sid : AddressSpaceId) (addr : Nat) :
      Quiet k (installDriverMapping k sid mapping args addr).kernel := by
    unfold installDriverMapping
    exact Quiet.modifySpace _ _ _ (fun space => Quiet.mapRegion_executable space _ _ _)
  unfold executeDriverMapping
  repeat' first
    | (apply SafeFrom.effect; assumption)
    | (apply SafeFrom.effect; exact Pid1Keep.trans (by assumption) (Pid1Keep.of_quiet (install _ _ _)))
    | (apply SafeFrom.effect; exact Pid1Keep.trans (by assumption) (Pid1Keep.of_quiet (safe_failedDriver _ _ _ _ _ _ (by assumption))))
    | with_reducible apply SafeFrom.of_safe (safe_mmapChoice ..)
    | sfrom_step

private theorem safe_mmapRoute {k tab} (d : LinuxUser.Syscalls.Files.DescriptorContext k tab)
    {method} (routed : LinuxUser.Syscalls.Files.FileOperations.mmapRoute d = .method method) (req) :
    Safe (method req) := by
  unfold LinuxUser.Syscalls.Files.FileOperations.mmapRoute at routed
  generalize eq : d.openFile.target = target at routed
  cases target <;> try contradiction
  case driver file =>
    injection routed with same; subst method
    cases file with
    | null _ | nsm _ => exact Safe.ret _
    | kvm object =>
      cases object <;> try exact Safe.ret _
      simp only [DriverFile.mapping]
      rename_i vcpu
      have read : Safe (Kvm.vcpuMapping vcpu req) := by unfold Kvm.vcpuMapping; repeat' safe_step
      intro ctx last val hc ran
      rw [StateT.run_map] at ran
      cases seen : (Kvm.vcpuMapping vcpu req).run ctx with
      | error _ => rw [seen] at ran; contradiction
      | ok pair => obtain ⟨_, _⟩ := pair; rw [seen] at ran; cases ran; exact read hc seen

set_option maxHeartbeats 2500000 in
private theorem safe_mmap {k raw answers cpu r} (hc : ChildCtx k)
    (ran : Syscalls.execute k 9 raw answers cpu = .ok r) :
    Pid1Keep k r.kernel ∧ NoSignalRestore r.outcome := by
  refine SafeOutcome.dispatch
    (handler := Handler.returning fun raw => Memory.Mmap.execute (Arguments.decode raw)) rfl hc
    (SafeOutcome.of_returning ?_) ran
  apply SafeFrom.safe; intro origin _
  unfold Memory.Mmap.execute
  repeat' first
    | (apply SafeFrom.effect; exact Pid1Keep.trans (by assumption) (Pid1Keep.of_quiet (safe_anonymousEffect ..)))
    | with_reducible apply safe_withoutDriver _ _ (by assumption)
    | with_reducible apply SafeFrom.of_safe (safe_driverMap ..)
    | with_reducible apply SafeFrom.of_safe (safe_fileBody _)
    | with_reducible apply SafeFrom.of_safe (safe_mmapRoute _ (by assumption) _)
    | with_reducible apply SafeFrom.of_safe (safe_mmapChoice ..)
    | sfrom_step

end MmapSafe

/-! ### `exit_group` (231) and `execve` (59) -/

private theorem safe_exitGroupBody (status : BitVec 32) : SafeOutcome (ExitGroup.execute status) := by
  intro ctx last out hc ran
  unfold ExitGroup.execute Exit.group at ran
  obtain ⟨tid, c1, r1, ran1⟩ := run_bind_ok ran
  obtain ⟨eq1, cur⟩ := run_getCurrent r1
  subst c1
  obtain ⟨task, c2, r2, ran2⟩ := run_bind_ok ran1
  obtain ⟨eq2, fcur⟩ := run_getCurrentTask r2
  subst c2
  have found : ctx.kernel.task? tid = some task := by simpa [KernelData.currentTask?, cur] using fcur
  obtain ⟨tidNe, otherPid⟩ := hc.current_nonInit cur found
  have ran := Transfers.run_get_bind ran2; dsimp only at ran
  obtain ⟨_, c3, checked, ran⟩ := run_bind_ok ran
  rw [Files.check_init_exit_eq] at checked
  cases allowed : task.process.requireNotGlobalInit ctx.kernel.hostFacts.nestedPidNamespace with
  | error _ => rw [allowed] at checked; contradiction
  | ok _ =>
    simp only [allowed, liftRequire] at checked; cases checked
    obtain ⟨members, c4, committed, ran⟩ := run_bind_ok ran
    have k4 := Safe.commitGroup task.process _ otherPid hc committed
    obtain ⟨memEq, _⟩ := Departs.commitGroup committed
    -- Every member in `members` belongs to `task.process ≠ .namespaceInit`, so `m.1 ≠ pid1`
    have memNe : ∀ m ∈ members, m.1 ≠ pid1 := by
      intro m hm eqPid
      rw [memEq] at hm
      unfold KernelData.threadsInOrder at hm
      obtain ⟨listed, grouped⟩ := List.mem_filter.mp (List.mem_mergeSort.mp hm)
      have fM : ctx.kernel.task? m.1 = some m.2 := by
        simpa only [KernelData.task?, Std.TreeMap.get?_eq_getElem?] using
          Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp listed
      rw [eqPid] at fM
      obtain ⟨initT, initF, initPr⟩ := hc.init
      obtain rfl : initT = m.2 := Option.some.inj (initF.symm.trans fM)
      have hEq : m.2.process = task.process := by simpa using grouped
      exact otherPid (hEq.symm.trans initPr)
    have ran := Walk.run_unless ran
    obtain ⟨yield, c5, asked, ran⟩ := run_bind_ok ran
    -- lean-x86: the yield and the last holder are read by choice readers
    -- (as in Fields.MasksReplyExitGroup).
    have same5 := Walk.Reads.yieldChoice asked
    have kk5 : Pid1Keep ctx.kernel c5.kernel := by rw [same5]; exact k4
    split at ran
    · obtain ⟨_, c6, r6, tail⟩ := run_bind_ok ran
      cases r6; cases tail
      exact ⟨kk5.trans (Pid1Keep.current_other _ none (by simp)), fun _ _ => nofun⟩
    · have ran := Transfers.run_get_bind ran
      try dsimp only at ran
      obtain ⟨choice, c6, rChoice, ran⟩ := run_bind_ok ran
      have same6 := Walk.Reads.lastHolder _ _ rChoice
      have kk6 : Pid1Keep ctx.kernel c6.kernel := by rw [same6]; exact kk5
      have finish (lastVal : Nat) (runF : (do
            Exit.runStages tid [.cleanup, .release, .notify] (some (tid.val != lastVal))
            forIn c5.kernel.tasks.toList PUnit.unit (fun (x : Tid × Task) _ => do
              if x.1 != tid && members.any (fun m => m.1 == x.1) then
                Exit.runStages x.1 [.cleanup, .release, .notify] (some (x.1.val != lastVal))
              pure (ForInStep.yield ()))
            pure Outcome.exits).run c6 = .ok (out, last)) :
          Pid1Keep ctx.kernel last.kernel ∧ NoSignalRestore out := by
        obtain ⟨_, s1, rSt, rest⟩ := run_bind_ok runF
        have ks1 := kk6.trans (Safe.exitRunStages tid tidNe _ (some (tid.val != lastVal)) (kk6.ctx hc) rSt)
        obtain ⟨_, s2, rLp, tail⟩ := run_bind_ok rest
        cases tail
        have lpSafe : Safe (forIn c5.kernel.tasks.toList PUnit.unit (fun (x : Tid × Task) _ => do
            if x.1 != tid && members.any (fun m => m.1 == x.1) then
              Exit.runStages x.1 [.cleanup, .release, .notify] (some (x.1.val != lastVal))
            pure (ForInStep.yield ()))) := by
          refine Safe.loop _ _ _ (fun x _ => ?_)
          by_cases cond : (x.1 != tid && members.any (fun m => m.1 == x.1)) = true
          · simp only [cond, ↓reduceIte]
            have hAny : members.any (fun m => m.1 == x.1) = true := (Bool.and_eq_true _ _).mp cond |>.2
            obtain ⟨m, hm, heq⟩ := List.any_eq_true.mp hAny
            have xNe : x.1 ≠ pid1 := by
              have : m.1 = x.1 := beq_iff_eq.mp heq
              rw [← this]; exact memNe m hm
            exact Safe.bind (Safe.exitRunStages x.1 xNe _ (some (x.1.val != lastVal))) (fun _ => Safe.ret _)
          · simp only [cond, Bool.false_eq_true, ↓reduceIte]
            exact Safe.ret _
        exact ⟨ks1.trans (lpSafe (ks1.ctx hc) rLp), fun _ _ => nofun⟩
      obtain ⟨holder, admitted⟩ := choice
      try dsimp only at ran
      exact finish holder ran

private theorem safe_exitGroup {k raw answers cpu r} (hc : ChildCtx k)
    (ran : Syscalls.execute k 231 raw answers cpu = .ok r) :
    Pid1Keep k r.kernel ∧ NoSignalRestore r.outcome :=
  SafeOutcome.dispatch (handler := fun raw => growingStacks (ExitGroup.execute (raw.arg1.setWidth 32)))
    rfl hc (SafeOutcome.growing (safe_exitGroupBody _)) ran

set_option maxHeartbeats 2500000 in
private theorem safe_execveBody {s : KernelState} {t : Tid} {task : Task}
    (mi : MachineInv s) (cur : s.external.current = some t) (found : s.external.task? t = some task)
    (child : t ≠ pid1) (raw : RawArguments) {ctx last : Context} {out : Outcome}
    (hc : ChildCtx ctx.kernel) (sameTasks : ctx.kernel.tasks = s.external.tasks)
    (sameCur : ctx.kernel.current = s.external.current)
    (ran : (Execve.execute raw).run ctx = .ok (out, last)) :
    Pid1Keep ctx.kernel last.kernel ∧ NoSignalRestore out := by
  obtain ⟨_, alone, init, initFound, _, _, apart⟩ := ChildCases.childApart mi found child
  have peersEmpty : ∀ g : KernelData, g.tasks = s.external.tasks →
      ((g.threadsInOrder task.process).filter (fun x => x.1 != t)).isEmpty = true := by
    intro g hT
    rw [List.isEmpty_iff, List.filter_eq_nil_iff]
    rintro ⟨a, b⟩ mem
    unfold KernelData.threadsInOrder at mem
    obtain ⟨listed, grouped⟩ := List.mem_filter.mp (List.mem_mergeSort.mp mem)
    have was : s.external.task? a = some b := by
      simpa only [KernelData.task?, hT, Std.TreeMap.get?_eq_getElem?] using
        Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp listed
    have sameP : b.process = task.process := by simpa using grouped
    rcases alone a b was with rfl | rfl
    · simp
    · obtain rfl : init = b := Option.some.inj (initFound.symm.trans was)
      exact (apart sameP).elim
  have curEq : ctx.kernel.current = some t := sameCur.trans cur
  have taskEq : ctx.kernel.task? t = some task := by simpa only [KernelData.task?, sameTasks] using found
  have goExec : ∀ (k0 : KernelData), k0 = ctx.kernel → ChildCtx k0 →
      k0.current = some t → k0.task? t = some task → k0.tasks = s.external.tasks →
      Execs.Outcomes (fun g => g = k0)
        (fun o g => Pid1Keep k0 g ∧ NoSignalRestore o) (Execve.execute raw) := by
    intro k0 _ hc0 cur0 task0 tasks0
    have nonInit := (hc0.current_nonInit cur0 task0).2
    have kkL : Pid1Keep k0 (k0.setTask t (LinuxLemmas.Execve.limitCleared task)) :=
      Pid1Keep.setTask_other k0 t _ child nonInit
    have kk01 : Pid1Keep k0 (k0.setTask t (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task))) :=
      Pid1Keep.setTask_other k0 t _ child nonInit
    have hc1 : ChildCtx (k0.setTask t (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task))) :=
      kk01.ctx hc0
    have leaf : ∀ work, Execs.Outcomes
        (fun g => g = k0.setTask t (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)))
        (fun o g => Pid1Keep k0 g ∧ NoSignalRestore o) (Execve.complete work) := by
      intro work c l o eq1 runC
      obtain ⟨k2, nr⟩ := SafeOutcome.execveComplete work (eq1 ▸ hc1) runC
      exact ⟨kk01.trans (eq1 ▸ k2), nr⟩
    intro c l o pre runE
    exact LinuxLemmas.Execve.execute_walk (T := fun o g => Pid1Keep k0 g ∧ NoSignalRestore o)
      cur0 task0 (peersEmpty k0 tasks0)
      (fun _ => ⟨.refl _, fun _ _ => nofun⟩) (fun _ _ => ⟨kkL, fun _ _ => nofun⟩)
      (fun _ => ⟨kk01, fun _ _ => nofun⟩) leaf pre runE
  exact goExec ctx.kernel rfl hc curEq taskEq sameTasks rfl ran

private theorem safe_execve {s : KernelState} {t : Tid} {raw answers r}
    (mi : MachineInv s) (hc : ChildCtx s.external)
    (call : KernelData.PendingSyscall s.external t) (child : t ≠ pid1)
    (ran : Syscalls.execute s.external 59 raw answers (Engine.cpuInfo P) = .ok r) :
    Pid1Keep s.external r.kernel ∧ NoSignalRestore r.outcome := by
  obtain ⟨cur, found, _⟩ := pendingSyscall_lookup call
  refine safe_dispatch_raw (handler := fun raw => growingStacks (Execve.execute raw)) rfl hc
    (fun body => ?_) ran
  have go : ∀ {ctx last out}, ChildCtx ctx.kernel →
      ctx.kernel.tasks = s.external.tasks → ctx.kernel.current = s.external.current →
      (growingStacks (Execve.execute raw)).run ctx = .ok (out, last) →
      Pid1Keep ctx.kernel last.kernel ∧ NoSignalRestore out := by
    intro ctx last out hc0 hT hC run
    unfold growingStacks at run
    dsimp only [StateT.run] at run
    generalize fuelEq : ctx.answers.length + 1 = fuel at run
    generalize stateEq : ctx.kernel = state at run hc0 hT hC ⊢
    generalize answersEq : ctx.answers = answers at run
    clear fuelEq stateEq answersEq
    induction fuel generalizing state answers with
    | zero => contradiction
    | succ fuel ih =>
      conv at run => lhs; whnf
      split at run
      · dsimp only at run
        split at run
        · obtain ⟨k1, nr⟩ := ih _ ((Pid1Keep.of_quiet (Quiet.grow ..)).ctx hc0)
            ((Quiet.grow ..).tasks.trans hT) ((Quiet.grow ..).current.trans hC) _ run
          exact ⟨(Pid1Keep.of_quiet (Quiet.grow ..)).trans k1, nr⟩
        · contradiction
      · rename_i val mid accepted
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj run)
        exact safe_execveBody mi cur found child raw hc0 hT hC accepted
      · contradiction
  exact go hc rfl rfl body

/-! ## Master dispatch for all 21 child syscall numbers -/

private def childOnlyNumbers : List Nat :=
  [0, 1, 2, 3, 8, 9, 10, 11, 12, 16, 19, 20, 33, 34, 59, 117, 119, 158, 218, 231, 302]

private theorem child_only_census :
    ∀ n ∈ childGateNumbers ++ Llama2c.allowedNumbers, n ∈ childOnlyNumbers := by
  decide

private theorem childReplyHandler_keep {s : KernelState} {t : Tid} {answers r}
    (mi : MachineInv s) (hc : ChildCtx s.external)
    (call : KernelData.PendingSyscall s.external t) (child : t ≠ pid1)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    Pid1Keep s.external r.kernel ∧ NoSignalRestore r.outcome := by
  have mem := child_only_census _ (mi.childCalls.pending_number child call)
  have targets := ChildCases.callerTargets mi call
  rcases List.mem_cons.mp mem with h | mem
  · rw [BitVec.eq_of_toNat_eq (y := 0#64) h] at ran
    exact safe_dispatch_raw (handler := fun raw => growingStacks (Files.Read.execute (Files.Read.Arguments.decode raw)))
      rfl hc (fun b => SafeAtTransfer.retry (safe_readBody _) hc mi.sockets targets b) ran
  rcases List.mem_cons.mp mem with h | mem
  · rw [BitVec.eq_of_toNat_eq (y := 1#64) h] at ran
    exact safe_dispatch_raw (handler := fun raw => growingStacks (Files.Write.execute (Files.Write.Arguments.decode raw)))
      rfl hc (fun b => SafeAtTransfer.retry (safe_writeBody _) hc mi.sockets targets b) ran
  rcases List.mem_cons.mp mem with h | mem
  · rw [BitVec.eq_of_toNat_eq (y := 2#64) h] at ran
    exact safe_open hc ran
  rcases List.mem_cons.mp mem with h | mem
  · rw [BitVec.eq_of_toNat_eq (y := 3#64) h] at ran
    exact safe_close hc ran
  rcases List.mem_cons.mp mem with h | mem
  · rw [BitVec.eq_of_toNat_eq (y := 8#64) h] at ran
    exact safe_lseek hc ran
  rcases List.mem_cons.mp mem with h | mem
  · rw [BitVec.eq_of_toNat_eq (y := 9#64) h] at ran
    exact safe_mmap hc ran
  rcases List.mem_cons.mp mem with h | mem
  · rw [BitVec.eq_of_toNat_eq (y := 10#64) h] at ran
    exact safe_mprotect hc ran
  rcases List.mem_cons.mp mem with h | mem
  · rw [BitVec.eq_of_toNat_eq (y := 11#64) h] at ran
    exact safe_munmap hc ran
  rcases List.mem_cons.mp mem with h | mem
  · rw [BitVec.eq_of_toNat_eq (y := 12#64) h] at ran
    exact safe_brk hc ran
  rcases List.mem_cons.mp mem with h | mem
  · have h16 : Engine.syscallNumber call.entry.context = 16 := BitVec.eq_of_toNat_eq h
    have site := ChildCases.ioctlSite mi call h16
    rw [h16] at ran
    exact safe_ioctl hc site ran
  rcases List.mem_cons.mp mem with h | mem
  · rw [BitVec.eq_of_toNat_eq (y := 19#64) h] at ran
    exact safe_dispatch_raw (handler := fun raw => growingStacks (Files.Readv.execute (Files.Readv.Arguments.decode raw)))
      rfl hc (fun b => SafeAtTransfer.retry (safe_readvBody _) hc mi.sockets targets b) ran
  rcases List.mem_cons.mp mem with h | mem
  · rw [BitVec.eq_of_toNat_eq (y := 20#64) h] at ran
    exact safe_dispatch_raw (handler := fun raw => growingStacks (Files.Writev.execute (Files.Writev.Arguments.decode raw)))
      rfl hc (fun b => SafeAtTransfer.retry (safe_writevBody _) hc mi.sockets targets b) ran
  rcases List.mem_cons.mp mem with h | mem
  · rw [BitVec.eq_of_toNat_eq (y := 33#64) h] at ran
    exact safe_dup2 hc ran
  rcases List.mem_cons.mp mem with h | mem
  · rw [BitVec.eq_of_toNat_eq (y := 34#64) h] at ran
    exact safe_pause hc ran
  rcases List.mem_cons.mp mem with h | mem
  · rw [BitVec.eq_of_toNat_eq (y := 59#64) h] at ran
    exact safe_execve mi hc call child ran
  rcases List.mem_cons.mp mem with h | mem
  · rw [BitVec.eq_of_toNat_eq (y := 117#64) h] at ran
    exact safe_setresuid hc ran
  rcases List.mem_cons.mp mem with h | mem
  · rw [BitVec.eq_of_toNat_eq (y := 119#64) h] at ran
    exact safe_setresgid hc ran
  rcases List.mem_cons.mp mem with h | mem
  · rw [BitVec.eq_of_toNat_eq (y := 158#64) h] at ran
    exact safe_archPrctl hc ran
  rcases List.mem_cons.mp mem with h | mem
  · rw [BitVec.eq_of_toNat_eq (y := 218#64) h] at ran
    exact safe_setTidAddress hc ran
  rcases List.mem_cons.mp mem with h | mem
  · rw [BitVec.eq_of_toNat_eq (y := 231#64) h] at ran
    exact safe_exitGroup hc ran
  rcases List.mem_cons.mp mem with h | mem
  · rw [BitVec.eq_of_toNat_eq (y := 302#64) h] at ran
    exact safe_prlimit64 hc ran
  cases mem

/-! ## Top-level `.reply` and `.resume` preservation theorems -/

private theorem scrubContext_classify {s : KernelState} {ctx : Machine.ThreadContext}
    (vis : Control.scrubContext s = some ctx) :
    (Control.selected s ∧ ctx = Machine.ThreadContext.capture s ∧
      ∃ t, s.external.task? pid1 = some t ∧ t.phase = .user) ∨
    (∃ t, s.external.task? pid1 = some t ∧ t.phase = .parked ctx) := by
  cases lookup : s.external.task? pid1 with
  | none => simp [Control.scrubContext, lookup] at vis
  | some t =>
    cases ph : t.phase with
    | user =>
      by_cases cur : s.external.current = some pid1
      · left
        have isU : (s.external.task? pid1).any (fun tk => tk.phase.isUser) = true := by
          simp [lookup, ph, Task.Phase.isUser]
        have live := Control.activeContext (s := s) cur isU
        exact ⟨⟨cur, isU⟩, (Option.some.inj (live.symm.trans vis)).symm, t, rfl, ph⟩
      · simp [Control.scrubContext, lookup, ph, cur, guard, bind, Option.bind] at vis
    | parked saved =>
      right
      have eq : saved = ctx := by simpa [Control.scrubContext, lookup, ph, bind, Option.bind, pure] using vis
      exact ⟨t, rfl, eq ▸ ph⟩
    | syscall _ | blocked _ _ | interrupted _ _ | starting _ _ | trapped _ | exiting _ | exec =>
      simp [Control.scrubContext, lookup, ph, bind, Option.bind] at vis

private theorem nonInit_of_mi {s : KernelState} (mi : MachineInv s) :
    ∀ tid task, s.external.task? tid = some task → tid ≠ pid1 → task.process ≠ .namespaceInit := by
  obtain ⟨_, facts⟩ := mi.procs
  intro tid task found ne
  rw [facts.leaders tid task found]
  intro eq
  exact ne (congrArg ProcessId.leaderTid eq)

/-- A child handler preserves the saved entry and iterator of a surviving PID 1 send.
This applies both to ordinary I/O and to the child lifecycle handlers. -/
theorem childReply_send_origin {s : KernelState} {t answers r e it}
    (mi : MachineInv s) (call : KernelData.PendingSyscall s.external t) (child : t ≠ pid1)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (after : Coverage.WaitingAt r.kernel pid1 e (.socket (.vsock (.send it)))) :
    Coverage.WaitingAt s.external pid1 e (.socket (.vsock (.send it))) := by
  obtain ⟨init, found, group, _, _⟩ := mi.pid1.pid1Process.task
  have ctx : ChildCtx s.external :=
    ⟨mi.pid1.pid1Process.rootNamespace, ⟨init, found, group⟩, mi.defaultActions,
      fun selected => child (Option.some.inj (call.selected.symm.trans selected)), nonInit_of_mi mi⟩
  obtain ⟨later, hit, _, same, _⟩ := (childReplyHandler_keep mi ctx call child ran).1.row init found
  obtain ⟨waiting, lookup, phase⟩ := after
  cases Option.some.inj (lookup.symm.trans hit)
  have was : sendWait? init.phase = some (e, it) := same.symm.trans (by rw [phase]; rfl)
  refine ⟨init, found, ?_⟩
  unfold sendWait? at was
  split at was
  · cases Option.some.inj was
    assumption
  · contradiction

theorem pid1VisibleKept_reply {h s w u es ctx answers}
    (_inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reply answers) = .next u es)
    (vis : Control.scrubContext s = some ctx) :
    Control.scrubContext u = some ctx := by
  obtain ⟨init, initF, initPr, _, _⟩ := mi.pid1.pid1Process.task
  have initParked : init.phase = .parked ctx ∧ s.external.current ≠ some pid1 := by
    rcases scrubContext_classify vis with ⟨sel, _, t, f, ph⟩ | ⟨t, f, ph⟩
    · obtain rfl : init = t := Option.some.inj (initF.symm.trans f)
      cases hta : s.external.taskAt? pid1 with
      | none => simp [Engine.step, sel.1, KernelData.pendingSyscall?, hta, initF, ph] at step
      | some ref =>
        have hteq : ref.task = init := Option.some.inj ((TaskAt.lookup ref).symm.trans initF)
        simp [Engine.step, sel.1, KernelData.pendingSyscall?, hta, hteq, initF, ph, Task.Phase.syscallEntry?] at step
    · obtain rfl : init = t := Option.some.inj (initF.symm.trans f)
      refine ⟨ph, fun cur => ?_⟩
      cases hta : s.external.taskAt? pid1 with
      | none => simp [Engine.step, cur, KernelData.pendingSyscall?, hta, initF, ph] at step
      | some ref =>
        have hteq : ref.task = init := Option.some.inj ((TaskAt.lookup ref).symm.trans initF)
        simp [Engine.step, cur, KernelData.pendingSyscall?, hta, hteq, initF, ph, Task.Phase.syscallEntry?] at step
  have hc : ChildCtx s.external :=
    ⟨mi.pid1.pid1Process.rootNamespace, ⟨init, initF, initPr⟩,
      mi.defaultActions, initParked.2, nonInit_of_mi mi⟩
  have keep : Pid1Keep s.external u.external := by
    rcases Coverage.reply_cases mi.seccomp step with ⟨_, _, notify, _⟩ | ⟨t, cur, branch⟩
    · obtain ⟨_, facts⟩ := mi.procs
      simp [KernelData.notifyParent, facts.noNotification] at notify
    · have child : t ≠ pid1 := fun eq => initParked.2 (cur.trans (congrArg some eq))
      rcases branch with ⟨call, r, _, ran, done_⟩ | ⟨task, work, r, found, phase, ran, done_⟩ |
          ⟨task, r, found, phase, _, _⟩ | ⟨task, ctx0, addr, res, found, phase, ran, done_⟩
      · obtain ⟨k1, nr⟩ := childReplyHandler_keep mi hc call child ran
        exact k1.trans (completeSyscall_keep (k1.ctx hc) child nr done_)
      · obtain ⟨k1, nr⟩ := SafeOutcome.run_outcome hc (SafeOutcome.growing (SafeOutcome.exitAdvance work)) ran
        exact k1.trans (completeSyscall_keep (k1.ctx hc) child nr done_)
      · exact (ChildCases.noExecPhase mi found phase).elim
      · obtain ⟨_, last, body, kEq⟩ := Resume.run_value ran
        have k1 : Pid1Keep s.external res.kernel := kEq ▸ Safe.cloneStart addr hc body
        have k2 : Pid1Keep res.kernel (res.kernel.modifyTask t fun tk => { tk with phase := .user }) :=
          Pid1Keep.modifyTask_other res.kernel t _ child (fun _ => rfl)
        exact (k1.trans k2).trans (deliverSignals_keep ((k1.trans k2).ctx hc) child done_)
  obtain ⟨t', f', ph', _, _⟩ := keep.initTask init initF (.inr ⟨ctx, initParked.1⟩)
  simp [Control.scrubContext, f', ph', initParked.1, bind, Option.bind, pure]

theorem pid1VisibleKept_resume {h s w u es ctx tid answers}
    (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.resume tid answers) = .next u es)
    (vis : Control.scrubContext s = some ctx) :
    Control.scrubContext u = some ctx := by
  obtain ⟨res, ran, rfl⟩ := Resume.resume_cases step
  obtain ⟨init, initF, initPr, initAlive, _⟩ := mi.pid1.pid1Process.task
  have initVis : init.phase = .user ∨ ∃ c, init.phase = .parked c := by
    rcases scrubContext_classify vis with ⟨_, _, t, f, ph⟩ | ⟨t, f, ph⟩
    · obtain rfl := Option.some.inj (initF.symm.trans f); exact .inl ph
    · obtain rfl := Option.some.inj (initF.symm.trans f); exact .inr ⟨ctx, ph⟩
  have nonInit0 := nonInit_of_mi mi
  have ready0 := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  have waits0 := ChildCases.reachedWaits inv mi tid
  -- Track PID 1's task (phase, process, exitWork) AND exact `current` preservation across `Syscalls.resume tid`.
  obtain ⟨_, last, body, kEq⟩ := Resume.run_value ran
  have resRel : ∃ t', res.kernel.task? pid1 = some t' ∧ t'.phase = init.phase ∧
      (s.external.current = some pid1 → res.kernel.current = some pid1) := by
    rw [kEq]
    unfold Syscalls.resume at body
    refine Installs.retry_fields
      (P := fun g => Quiet s.external g ∧ OnlyVsockSockets g)
      (Q := fun u => ∃ t', u.task? pid1 = some t' ∧ t'.phase = init.phase ∧
        (s.external.current = some pid1 → u.current = some pid1))
      (fun g id start count perm kind held =>
        ⟨held.1.trans (Quiet.grow g id start count perm kind), by
          unfold StackGrowth.grow; split <;> exact held.2⟩)
      (fun {ctx0 last0 v} held action => ?_)
      ⟨.refl s.external, mi.sockets⟩ body
    obtain ⟨q0, socks0⟩ := held
    have lookup0 (x : Tid) : ctx0.kernel.task? x = s.external.task? x := by
      simp only [KernelData.task?, q0.tasks]
    unfold withDriverReleaseOnCompletion at action
    have tail := Transfers.run_get_bind action
    split at tail
    rotate_left
    · cases tail
    obtain ⟨val, mid, stepRan, tail⟩ := run_bind_ok tail
    obtain ⟨task, entry, wait, found0, blocked0, off0, _, trace⟩ :=
      Resume.resumeStep_trace ((Handled.of_quiet q0).ready ready0) socks0
        (fun t e w hit => waits0 t e w (lookup0 tid ▸ hit)) stepRan
    have gateW : GateWait wait := waits0 task entry wait (lookup0 tid ▸ found0) blocked0
    have tidNe : tid ≠ pid1 := by
      rintro rfl
      have eqT := Option.some.inj ((lookup0 pid1 ▸ found0).symm.trans initF)
      rw [← eqT, blocked0] at initVis
      rcases initVis with h | ⟨_, h⟩ <;> cases h
    -- Run `RetryTrace` with `Pid1Keep` starting from `Resume.started ctx0.kernel tid task entry`
    have midRel : ∃ t', mid.kernel.task? pid1 = some t' ∧ t'.phase = init.phase ∧
        (s.external.current = some pid1 → mid.kernel.current = some pid1) := by
      cases trace with
      | @intro bodyW cW midW outW committed esW chosen eqStart bodyRan recorded released =>
        let st := Resume.started ctx0.kernel tid task entry
        have stInit : st.task? pid1 = some init := by
          unfold st Resume.started
          rw [task?_setTask, ite_eq_right tidNe]
          exact (lookup0 pid1).trans initF
        have stNonInit : ∀ x tk, st.task? x = some tk → x ≠ pid1 → tk.process ≠ .namespaceInit := by
          intro x tk got xNe
          unfold st Resume.started at got
          rw [task?_setTask] at got
          split at got
          · cases got; exact nonInit0 tid task (lookup0 tid ▸ found0) tidNe
          · exact nonInit0 x tk (lookup0 x ▸ got) xNe
        have hcSt : ChildCtx st :=
          ⟨q0.host ▸ mi.pid1.pid1Process.rootNamespace, ⟨init, stInit, initPr⟩,
            (Handled.of_quiet q0).ready ready0 |>.actions,
            fun eq => tidNe (Option.some.inj eq), stNonInit⟩
        have kBody0 := (safe_chosenBody gateW chosen (by rw [eqStart]; exact hcSt) bodyRan).1
        have kBody : Pid1Keep st midW.kernel := by rw [eqStart] at kBody0; exact kBody0
        have kRec : Pid1Keep midW.kernel committed := by
          cases recorded with
          | returns id curT val hcur hfound =>
            have idNe : id ≠ pid1 := fun eq => (kBody.notCurrent hcSt.notCur) (hcur.trans (congrArg some eq))
            exact Pid1Keep.setTask_other _ id _ idNe ((kBody.ctx hcSt).current_nonInit hcur hfound).2
          | blocked => exact .refl _
          | exits => exact .refl _
        obtain ⟨tC, fC, phC, _, exC⟩ := (kBody.trans kRec).initTask init stInit initVis
        have exNone : tC.exitWork = none := exC.trans initAlive
        have finalCur : s.external.current = some pid1 →
            Resume.restoredSelection ctx0.kernel committed outW = some pid1 := by
          intro curPid
          have cur0 : ctx0.kernel.current = some pid1 := q0.current.trans curPid
          unfold Resume.restoredSelection
          split
          · simp [cur0, fC, exNone]
          · exact cur0
        have kRel : Pid1Keep { committed with current := Resume.restoredSelection ctx0.kernel committed outW } mid.kernel :=
          Pid1Keep.releaseOpenFilesChecked released
        obtain ⟨tM, fM, phM, _, _⟩ := kRel.initTask tC fC (phC ▸ initVis)
        -- `releaseOpenFilesChecked` is `Quiet` on `ReleaseOk` (`Resume.releaseMany`), preserving `current`.
        have relCur : mid.kernel.current = Resume.restoredSelection ctx0.kernel committed outW := by
          have recFiles : committed.openFiles = midW.kernel.openFiles := by
            cases recorded <;> rfl
          have recSocks : committed.sockets = midW.kernel.sockets := by
            cases recorded <;> rfl
          have stReady : Files.DeliveryReady st := by
            refine ⟨(Handled.of_quiet q0).ready ready0 |>.root, ?_, (Handled.of_quiet q0).ready ready0 |>.actions⟩
            rw [stInit]; simp [initPr]
          have stSocks : OnlyVsockSockets st := socks0
          have getPipeTarget : ∀ {file : OpenFileId} {f : OpenFile × PipeId → SysM Outcome} {c : Context},
              c.kernel = st →
              (((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.getPipe) file) >>= f).run c = .ok (outW, midW) →
              Handled st midW.kernel →
              ∀ held, midW.kernel.openFiles.openFiles.get? file = some held →
                ∀ sid, held.target ≠ .socket sid := by
            intro file f c eqS ranP handP held got sid eqSock
            obtain ⟨⟨opened, p⟩, _, lookup, _⟩ := run_bind_ok ranP
            have gp : st.openFiles.openFiles.get? file = some opened ∧ opened.target = .pipe p := by
              rw [← eqS]
              revert lookup
              run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
                `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.getPipe))))
              intro lk
              have t := Transfers.run_get_bind lk
              split at t
              · rename_i _ pres
                split at t
                · rename_i _ tested; cases t
                  refine ⟨pres, ?_⟩
                  cases htg : opened.target <;> simp [OpenTarget.testPipe, htg] at tested
                  rw [tested]
                · cases t
                · cases t
              · cases t
            obtain ⟨before, was, _, kept⟩ := handP.replied.files.opened file held got
            obtain rfl : opened = before := Option.some.inj (gp.1.symm.trans was)
            rw [gp.2] at kept
            rcases kept with same | ⟨_, _, _, bad⟩ | ⟨_, _, _, bad⟩ | ⟨_, _, _, bad⟩
            · rw [same] at eqSock; cases eqSock
            · cases bad
            · cases bad
            · cases bad
          have memReleaseRef : ∀ (held : OpenFileId → Bool) (other : OpenFileId),
              other ∈ wait.releaseOrder held → other ∈ wait.references := by
            intro held other mem
            cases wait <;> try exact False.elim gateW
            all_goals exact (List.mem_filter.mp mem).1
          have pipeRelOk : ∀ {file : OpenFileId},
              wait.references = [file] →
              (∀ held, midW.kernel.openFiles.openFiles.get? file = some held → ∀ sid, held.target ≠ .socket sid) →
              Resume.ReleaseOk (wait.releaseOrder ({ committed with current := Resume.restoredSelection ctx0.kernel committed outW } : KernelData).openFileHeld)
                { committed with current := Resume.restoredSelection ctx0.kernel committed outW } := by
            intro file refs noSock
            right
            intro other mem held got sid eqSock
            have memRef : other ∈ wait.references := memReleaseRef _ other mem
            rw [refs] at memRef
            obtain rfl : other = file := by simpa using memRef
            exact noSock held (recFiles ▸ got) sid eqSock
          have emptyRelOk : wait.references = [] →
              Resume.ReleaseOk (wait.releaseOrder ({ committed with current := Resume.restoredSelection ctx0.kernel committed outW } : KernelData).openFileHeld)
                { committed with current := Resume.restoredSelection ctx0.kernel committed outW } := by
            intro refs; right; intro other mem
            have memRef : other ∈ wait.references := memReleaseRef _ other mem
            rw [refs] at memRef; cases memRef
          have relOk : Resume.ReleaseOk
              (wait.releaseOrder ({ committed with current := Resume.restoredSelection ctx0.kernel committed outW } : KernelData).openFileHeld)
              { committed with current := Resume.restoredSelection ctx0.kernel committed outW } := by
            cases wait <;> try exact False.elim gateW
            case pipeRead file _ _ =>
              refine pipeRelOk rfl (fun held got sid => ?_)
              cases chosen with
              | interrupt h =>
                cases h
                have hP := (Resume.pipeInterruptRead file (origin := st) (eqStart ▸ .refl st) bodyRan).1
                exact getPipeTarget eqStart (by unfold Pipe.interruptRead at bodyRan; exact bodyRan) hP held got sid
              | retry h =>
                cases h
                have hP := (Resume.pipeResumeRead file _ _ (origin := st) (eqStart ▸ .refl st) bodyRan).1
                exact getPipeTarget eqStart (by unfold Pipe.resumeRead at bodyRan; exact bodyRan) hP held got sid
              | signal h => cases h
            case pipeWrite file _ _ _ =>
              refine pipeRelOk rfl (fun held got sid => ?_)
              cases chosen with
              | interrupt h =>
                cases h
                have hP := (Resume.pipeInterruptWrite file _ (origin := st) (eqStart ▸ .refl st) bodyRan).1
                exact getPipeTarget eqStart (by unfold Pipe.interruptWrite at bodyRan; exact bodyRan) hP held got sid
              | retry h =>
                cases h
                have hP := (Resume.pipeResumeWrite stReady file _ _ _ (eqStart ▸ .refl st) bodyRan).1
                exact getPipeTarget eqStart (by unfold Pipe.resumeWrite at bodyRan; exact bodyRan) hP held got sid
              | signal h => cases h
            case pipeReadv file _ _ =>
              refine pipeRelOk rfl (fun held got sid => ?_)
              cases chosen with
              | interrupt h =>
                cases h
                have hP := (Resume.pipeInterruptRead file (origin := st) (eqStart ▸ .refl st) bodyRan).1
                exact getPipeTarget eqStart (by unfold Pipe.interruptRead at bodyRan; exact bodyRan) hP held got sid
              | retry h =>
                cases h
                have hP := (Resume.pipeResumeRead file _ _ (origin := st) (eqStart ▸ .refl st) bodyRan).1
                exact getPipeTarget eqStart (by unfold Pipe.resumeRead at bodyRan; exact bodyRan) hP held got sid
              | signal h => cases h
            case pipeWritev file _ _ _ =>
              refine pipeRelOk rfl (fun held got sid => ?_)
              cases chosen with
              | interrupt h =>
                cases h
                have hP := (Resume.pipeInterruptWrite file _ (origin := st) (eqStart ▸ .refl st) bodyRan).1
                exact getPipeTarget eqStart (by unfold Pipe.interruptWrite at bodyRan; exact bodyRan) hP held got sid
              | retry h =>
                cases h
                have hP := (Resume.pipeResumeWrite stReady file _ _ _ (eqStart ▸ .refl st) bodyRan).1
                exact getPipeTarget eqStart (by unfold Pipe.resumeWrite at bodyRan; exact bodyRan) hP held got sid
              | signal h => cases h
            case child => exact emptyRelOk rfl
            case pause => exact emptyRelOk rfl
            case sleep => exact emptyRelOk rfl
            case socket sw =>
              cases sw <;> try exact False.elim gateW
              rename_i vw
              cases vw with
              | connect file =>
                left
                have hS : OnlyVsockSockets midW.kernel := by
                  cases chosen with
                  | interrupt h => cases h; exact Files.vsock_resume_connect_protocols file true (eqStart ▸ stSocks) bodyRan
                  | retry h => cases h; exact Files.vsock_resume_connect_protocols file false (eqStart ▸ stSocks) bodyRan
                  | signal h => cases h
                intro sid sock got
                exact hS sid sock (by simpa only [KernelData.socket?, recSocks] using got)
              | send iter =>
                left
                have hS : OnlyVsockSockets midW.kernel := by
                  cases chosen with
                  | interrupt h => cases h; exact (Resume.ReadyProtocols.resumeSend iter true (eqStart ▸ stReady) (eqStart ▸ stSocks) bodyRan).2
                  | retry h => cases h; exact (Resume.ReadyProtocols.resumeSend iter false (eqStart ▸ stReady) (eqStart ▸ stSocks) bodyRan).2
                  | signal h => cases h
                intro sid sock got
                exact hS sid sock (by simpa only [KernelData.socket?, recSocks] using got)
              | receive iter =>
                left
                have hS : OnlyVsockSockets midW.kernel := by
                  cases chosen with
                  | interrupt h => cases h; exact Files.vsock_resume_receive_protocols iter true (eqStart ▸ stSocks) bodyRan
                  | retry h => cases h; exact Files.vsock_resume_receive_protocols iter false (eqStart ▸ stSocks) bodyRan
                  | signal h => cases h
                intro sid sock got
                exact hS sid sock (by simpa only [KernelData.socket?, recSocks] using got)
          exact (Resume.releaseMany relOk released).current
        exact ⟨tM, fM, phM.trans phC, fun hcur => relCur.trans (finalCur hcur)⟩
    have tail := Transfers.run_get_bind tail
    split at tail
    · obtain ⟨_, c2, sweep, fin⟩ := run_bind_ok tail
      cases fin
      have qDrv := Resume.Quiets.driver _ sweep
      obtain ⟨t', f', ph', cur'⟩ := midRel
      exact ⟨t', by simpa only [KernelData.task?, qDrv.tasks] using f', ph',
        fun hcur => qDrv.current.trans (cur' hcur)⟩
    · cases tail
      exact midRel
  obtain ⟨t', f', ph', cur'⟩ := resRel
  rcases scrubContext_classify vis with ⟨sel, cap, t, f, ph⟩ | ⟨t, f, ph⟩
  · obtain rfl : init = t := Option.some.inj (initF.symm.trans f)
    have curU : res.kernel.current = some pid1 := cur' sel.1
    have isU : (res.kernel.task? pid1).any (fun tk => tk.phase.isUser) = true := by
      simp [f', ph', ph, Task.Phase.isUser]
    have live := Control.activeContext (s := { s with external := res.kernel }) curU isU
    rw [live]; exact congrArg some cap.symm
  · obtain rfl : init = t := Option.some.inj (initF.symm.trans f)
    simp [Control.scrubContext, f', ph', ph, bind, Option.bind, pure]

/-- Closed `Receive.Pid1VisibleKept` obligation (strictly standard axioms). -/
theorem pid1VisibleKept_closed : Receive.Pid1VisibleKept := by
  intro h s w d u es ctx inv mi dec step vis
  rcases dec with ⟨answers, rfl⟩ | ⟨tid, answers, rfl⟩
  · exact pid1VisibleKept_reply inv mi step vis
  · exact pid1VisibleKept_resume inv mi step vis

end ProvableZdr.Gate.Proof.Receive
