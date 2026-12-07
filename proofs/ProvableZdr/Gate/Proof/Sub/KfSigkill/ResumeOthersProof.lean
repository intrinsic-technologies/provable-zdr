import ProvableZdr.Gate.Proof.Sub.KfSigkill.ResumeOthers
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ResumeOuter
import ProvableZdr.Gate.Proof.Sub.KfSigkill.RangedResume
import ProvableZdr.Gate.Contracts.Wire.Vsock

/-! # A resume of PID 1 leaves the other signal rows

`OtherRows base k` holds both clauses of `Pid1ResumeOthers` between two kernels: every task
other than PID 1 and every group other than init's keeps its signal view (or is gone). It is
transitive, and every `SetterFrame` gives it.

A resume of PID 1 runs the chosen body of PID 1's gate wait as PID 1 (`Resume.started` selects
it). The bodies are walked as in `ResumeKill`, with `OtherRows` in place of `ResumeKillStep`:

* `OSafe` walks a body that sends no signal;
* `CSafe` also knows that PID 1 is the current task, until the body's `SIGPIPE` is sent. The
  `SIGPIPE` then goes to PID 1 (its row is excluded), and a fatal one would be an exit of init's
  group, which `Files.check_init_exit_eq` refuses.

A `wait4` retry reaps a zombie (`reap_task_signalView`, `wait4_retained_signals`); recording the
outcome, restoring the selection and releasing the wait keep the task and group tables. -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.VM Walk

/-- Both clauses of `Pid1ResumeOthers` between two kernels. -/
structure OtherRows (base k : KernelData) : Prop where
  tasks : ∀ c t, c ≠ pid1 → k.task? c = some t →
    ∃ old, base.task? c = some old ∧ taskSignalView t = taskSignalView old
  groups : ∀ pid p, pid ≠ .namespaceInit → k.process? pid = some p →
    ∃ old, base.process? pid = some old ∧ processSignalView p = processSignalView old

namespace OtherRows

theorem refl (k : KernelData) : OtherRows k k :=
  ⟨fun _ t _ hit => ⟨t, hit, rfl⟩, fun _ p _ hit => ⟨p, hit, rfl⟩⟩

theorem trans {a b c : KernelData} (ab : OtherRows a b) (bc : OtherRows b c) : OtherRows a c := by
  refine ⟨fun q t ne hit => ?_, fun pid p ne hit => ?_⟩
  · obtain ⟨mid, was, same⟩ := bc.tasks q t ne hit
    obtain ⟨old, first, same'⟩ := ab.tasks q mid ne was
    exact ⟨old, first, same.trans same'⟩
  · obtain ⟨mid, was, same⟩ := bc.groups pid p ne hit
    obtain ⟨old, first, same'⟩ := ab.groups pid mid ne was
    exact ⟨old, first, same.trans same'⟩

theorem of_views {k u : KernelData}
    (tasks : ∀ q, q ≠ pid1 → (u.task? q).map taskSignalView = (k.task? q).map taskSignalView)
    (groups : ∀ pid, pid ≠ .namespaceInit → ∀ p, u.process? pid = some p →
      ∃ old, k.process? pid = some old ∧ processSignalView p = processSignalView old) :
    OtherRows k u := by
  refine ⟨fun q t ne hit => ?_, fun pid p ne hit => groups pid ne p hit⟩
  have same := tasks q ne
  rw [hit] at same
  cases was : k.task? q with
  | none => rw [was] at same; cases same
  | some old =>
    rw [was] at same
    exact ⟨old, rfl, Option.some.inj same⟩

theorem setter {k u : KernelData} (fr : SetterFrame k u) : OtherRows k u := by
  refine of_views (fun q _ => fr.tasks q) (fun pid _ p hit => ?_)
  have same := fr.processes pid
  rw [hit] at same
  cases was : k.process? pid with
  | none => rw [was] at same; cases same
  | some old =>
    rw [was] at same
    exact ⟨old, rfl, Option.some.inj same⟩

theorem tables {k u : KernelData} (tasks : u.tasks = k.tasks) (procs : u.processes = k.processes) :
    OtherRows k u :=
  setter (SetterFrame.of_tables tasks procs)

/-- Setting PID 1's task. -/
theorem set_pid1 (k : KernelData) (t : Task) : OtherRows k (k.setTask pid1 t) := by
  refine of_views (fun q ne => ?_) (fun pid _ p hit => ⟨p, hit, rfl⟩)
  rw [task?_setTask, ite_eq_right (fun same => ne same.symm)]

/-- Setting a task to one with the same signal view. -/
theorem set_view {k : KernelData} {q : Tid} {t : Task} (hit : k.task? q = some t) (new : Task)
    (view : taskSignalView new = taskSignalView t) : OtherRows k (k.setTask q new) := by
  refine of_views (fun x _ => ?_) (fun pid _ p hit => ⟨p, hit, rfl⟩)
  rw [task?_setTask]
  split
  · rename_i same; subst same; simp [hit, view]
  · rfl

/-- Modifying PID 1's task. -/
theorem modify_pid1 (k : KernelData) (f : Task → Task) : OtherRows k (k.modifyTask pid1 f) := by
  refine of_views (fun q ne => ?_) (fun pid _ p hit => ⟨p, hit, rfl⟩)
  rw [task?_modifyTask, ite_eq_right (fun same => ne same.symm)]

theorem memory {k u : KernelData} (frame : Procs.MemoryFrame k u) : OtherRows k u := by
  cases frame
  exact tables rfl rfl

/-- Reaping a zombie and charging its usage to the parent. -/
theorem reap (k : KernelData) (pid parent : ProcessId) (usage : ResourceUsage) :
    OtherRows k ((k.reapProcess pid).modifyProcess parent
      (fun p => {p with reapedUsage := p.reapedUsage.add usage})) := by
  refine of_views (fun q _ => ?_) (fun q _ p hit => ?_)
  · exact reap_task_signalView k pid q
  · obtain ⟨old, was, pend, group, leader⟩ := wait4_retained_signals k pid parent q usage hit
    exact ⟨old, was, by simp [processSignalView, pend, group, leader]⟩

end OtherRows

/-! ## The walk without a signal -/

/-- The kernel facts carried by the walks. -/
abbrev OHold (base k : KernelData) : Prop := OtherRows base k ∧ MaskSteps.ReadyRows k

/-- A step keeps `OtherRows base` and the mask rows. -/
abbrev OSafe (base : KernelData) {α : Type} (op : SysM α) : Prop :=
  Files.WriteActions.KernelKeeps (OHold base) op

namespace OSafe
variable {base : KernelData}
open Contracts.Reply.HandlerEvents Files.WriteActions LinuxUser.Syscalls.Socket

theorem of_step {α : Type} {op : SysM α}
    (kernel : ∀ {c next v}, op.run c = .ok (v,next) → OtherRows c.kernel next.kernel)
    (mask : MaskSteps.Safe op) : OSafe base op :=
  fun h ran => ⟨h.1.trans (kernel ran), mask h.2 ran⟩

theorem setter {α : Type} {op : SysM α} (mask : MaskSteps.Safe op) (frame : SetterFrame.Action op) :
    OSafe base op :=
  of_step (fun ran => OtherRows.setter (frame ran)) mask

theorem sameTables {α} {op : SysM α} (mask : MaskSteps.Safe op)
    (frame : ∀ {c l value}, op.run c = .ok (value,l) →
      l.kernel.tasks = c.kernel.tasks ∧ l.kernel.processes = c.kernel.processes) : OSafe base op :=
  of_step (fun ran => OtherRows.tables (frame ran).1 (frame ran).2) mask

theorem read {α : Type} {op : SysM α} (reads : Reads op) : OSafe base op := fun h ran => reads ran ▸ h

theorem ret {α : Type} (x : α) : OSafe base (pure x : SysM α) := KernelKeeps.ret x
theorem stop {α : Type} (err : Stop) : OSafe base (throw err : SysM α) := KernelKeeps.stop err

theorem seq {α β : Type} {act : SysM α} {f : α → SysM β} (head : OSafe base act)
    (tail : ∀ a, OSafe base (f a)) : OSafe base (act >>= f) := KernelKeeps.seq head tail

theorem branch (c : Prop) [Decidable c] {α : Type} (yes no : SysM α) (left : OSafe base yes)
    (right : OSafe base no) : OSafe base (if c then yes else no) := by
  split <;> assumption

theorem listLoop {α β : Type} (xs : List α) (z : β) (f : α → β → SysM (ForInStep β))
    (each : ∀ x a, OSafe base (f x a)) : OSafe base (forIn xs z f) := by
  induction xs generalizing z with
  | nil => exact ret z
  | cons x xs ih =>
    rw [List.forIn_cons]
    apply seq (each x z)
    rintro (_ | _) <;> first | exact ret _ | exact ih _

theorem rangeLoop {β : Type} (r : Std.Legacy.Range) (z : β) (f : Nat → β → SysM (ForInStep β))
    (each : ∀ i a, OSafe base (f i a)) : OSafe base (forIn r z f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']; exact listLoop _ z f each

theorem getState : OSafe base (get : SysM Context) := read Reads.getState
theorem answer : OSafe base readAnswer := read Reads.answer
theorem task : OSafe base getCurrentTask := read Reads.task
theorem current : OSafe base getCurrent := read Reads.current
theorem succeeds (err) : OSafe base (readSucceedsOr err) := read (Reads.succeeds err)
theorem errors (es) : OSafe base (readErrorAnswer? es) := read (Reads.errors es)

theorem readBuffers (buffers n fault) : OSafe base (LinuxUser.Syscalls.Files.readBuffers buffers n fault) :=
  setter (MaskSteps.Safe.readBuffers _ _ _) (SetterFrame.PipeIO.gather _ _ _)

theorem scatterCount (buffers bytes count) : OSafe base (LinuxUser.Syscalls.Files.scatterWithCount buffers bytes count) :=
  setter (MaskSteps.Safe.scatterCount _ _ _) (SetterFrame.PipeIO.scatter _ _ _)

theorem socketHeld (file) : OSafe base
    ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.held) file) :=
  setter (MaskSteps.Safe.socketHeld _)
    (ProvableZdr.Gate.Proof.SetterFrame.VsockCall.held _)

theorem getPipe (file) : OSafe base ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.getPipe) file) :=
  setter (MaskSteps.Safe.getPipe _)
    ((privconst% ProvableZdr.Gate.Proof.ProcFrames ProvableZdr.Gate.Proof.SetterFrame.PipeIO.held) _)

theorem pipeOf (id) : OSafe base ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.pipeOf) id) :=
  setter (MaskSteps.Safe.pipeOf _)
    ((privconst% ProvableZdr.Gate.Proof.ProcFrames ProvableZdr.Gate.Proof.SetterFrame.PipeIO.lookup) _)

theorem block (w) : OSafe base (LinuxUser.Syscalls.block w) :=
  setter (MaskSteps.Safe.block _) (SetterFrame.blocking _)

theorem notifyAfterWrite (id first) : OSafe base
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyAfterWrite) id first) :=
  setter (MaskSteps.Safe.notifyAfterWrite _ _)
    ((privconst% ProvableZdr.Gate.Proof.ProcFrames ProvableZdr.Gate.Proof.SetterFrame.PipeIO.notify_after_write) _ _)

theorem setVsock (id : SocketId) (st : LinuxUser.Socket.VsockState) : OSafe base
    ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.setState) id st) :=
  sameTables (MaskSteps.Safe.setVsock id st) (by rintro _ _ _ ⟨⟩; exact ⟨rfl,rfl⟩)

theorem setPipe (id : PipeId) (p : LinuxUser.Pipe) : OSafe base
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.setPipe) id p) :=
  sameTables (MaskSteps.Safe.setPipe id p) (by rintro _ _ _ ⟨⟩; exact ⟨rfl,rfl⟩)

theorem notifyReaders (id : PipeId) : OSafe base
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyReaders) id) :=
  sameTables (MaskSteps.Safe.notifyReaders id) (by rintro _ _ _ ⟨⟩; exact ⟨rfl,rfl⟩)

theorem emit (id : SocketId) (out) : OSafe base (Network.emit id out) := by
  rintro ⟨k,answers,es,g,cpu⟩ _ _ h ⟨⟩
  exact h

theorem discardAnswer : OSafe base (discard readAnswer) := by
  rintro ⟨k,answers,ev,g,cpu⟩ _ _ h run
  cases answers <;> cases run; exact h

end OSafe

/-! ## The walk up to PID 1's `SIGPIPE` -/

/-- A step started with PID 1 current keeps `OtherRows base` and the mask rows. -/
def CSafe (base : KernelData) {α : Type} (op : SysM α) : Prop :=
  ∀ {c next v}, OHold base c.kernel → c.kernel.current = some pid1 → op.run c = .ok (v,next) →
    OHold base next.kernel

namespace CSafe
variable {base : KernelData}

theorem of_safe {α : Type} {op : SysM α} (s : OSafe base op) : CSafe base op :=
  fun h _ ran => s h ran

theorem seqRead {α β : Type} {a : SysM α} {f : α → SysM β} (r : Reads a)
    (tail : ∀ x, CSafe base (f x)) : CSafe base (a >>= f) := by
  intro c next v h cur ran
  obtain ⟨x, mid, first, second⟩ := run_bind_ok ran
  have eq := r first
  exact tail x (eq ▸ h) (eq ▸ cur) second

theorem seqSafe {α β : Type} {a : SysM α} {f : α → SysM β} (head : CSafe base a)
    (tail : ∀ x, OSafe base (f x)) : CSafe base (a >>= f) := by
  intro c next v h sel ran
  obtain ⟨x, mid, first, second⟩ := run_bind_ok ran
  exact tail x (head h sel first) second

theorem currentBind {β : Type} {f : Tid → SysM β} (tail : CSafe base (f pid1)) :
    CSafe base (getCurrent >>= f) := by
  intro c next v h sel ran
  obtain ⟨x, mid, first, second⟩ := run_bind_ok ran
  obtain ⟨rfl, cur⟩ := run_getCurrent first
  rw [sel] at cur
  cases cur
  exact tail h sel second

theorem branch (c : Prop) [Decidable c] {α : Type} (yes no : SysM α) (left : CSafe base yes)
    (right : CSafe base no) : CSafe base (if c then yes else no) := by
  split <;> assumption

/-- PID 1's `SIGPIPE`: queued on PID 1, dropped, or fatal to init's group (refused). -/
theorem signal (receiver : Task) : CSafe base (Tkill.send pid1 receiver Signal.SIGPIPE Signal.SI_USER) := by
  intro c last out h sel ran
  have mask := MaskSteps.Safe.signal pid1 receiver h.2 ran
  refine ⟨?_, mask⟩
  unfold Tkill.send at ran
  obtain ⟨how, mid, prep, rest⟩ := run_bind_ok ran
  have eq := io_prepare_kernel (Or.inl rfl) pid1 receiver Signal.SI_USER c mid how prep
  cases how with
  | dropped _ => cases rest; exact eq ▸ h.1
  | queued info =>
    obtain ⟨_, next, queue, done_⟩ := run_bind_ok rest
    cases done_; cases queue
    exact (eq ▸ h.1).trans (OtherRows.modify_pid1 _ _)
  | fatal =>
    obtain ⟨caller, next, get, fatal⟩ := run_bind_ok rest
    obtain ⟨rfl, hit⟩ := run_getCurrentTask get
    rw [eq] at hit
    obtain ⟨t, found, identity⟩ := Option.map_eq_some_iff.mp h.2.2.init
    have same : t = caller := by
      simpa only [KernelData.currentTask?, sel, Option.bind_some, found, Option.some.injEq] using hit
    subst caller
    unfold SendSignal.killCaller at fatal
    rw [identity] at fatal
    unfold Exit.fatal at fatal
    simp only [StateT.run_bind, StateT.run_get, pure_bind, Files.check_init_exit_eq, eq, h.2.2.root] at fatal
    contradiction

theorem seqSignal {β : Type} {f : Outcome → SysM β} (receiver : Task) (tail : ∀ x, OSafe base (f x)) :
    CSafe base (Tkill.send pid1 receiver Signal.SIGPIPE Signal.SI_USER >>= f) :=
  seqSafe (signal receiver) tail

end CSafe

/-! ## The resume bodies of the gate's waits -/

namespace ResumeOthers
variable {base : KernelData}
open Contracts.Reply.HandlerEvents Files.WriteActions LinuxUser.Syscalls.Socket

local macro "others_walk" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact OSafe.getState
  | with_reducible exact OSafe.task
  | with_reducible exact OSafe.current
  | with_reducible exact OSafe.answer
  | with_reducible apply OSafe.succeeds
  | with_reducible apply OSafe.errors
  | with_reducible apply OSafe.readBuffers
  | with_reducible apply OSafe.scatterCount
  | with_reducible apply OSafe.socketHeld
  | with_reducible apply OSafe.getPipe
  | with_reducible apply OSafe.pipeOf
  | with_reducible apply OSafe.block
  | with_reducible apply OSafe.notifyAfterWrite
  | with_reducible apply OSafe.setVsock
  | with_reducible apply OSafe.setPipe
  | with_reducible apply OSafe.notifyReaders
  | with_reducible apply OSafe.emit
  | with_reducible exact OSafe.discardAnswer
  | with_reducible apply OSafe.ret
  | with_reducible apply OSafe.stop
  | with_reducible apply OSafe.branch
  | with_reducible refine OSafe.seq ?_ (fun _ => ?_)
  | with_reducible refine OSafe.listLoop _ _ _ (fun _ _ => ?_)
  | with_reducible refine OSafe.rangeLoop _ _ _ (fun _ _ => ?_)
  | split)

theorem heldReads (file : OpenFileId) :
    Reads ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.held) file) := by
  change Reads (Contracts.Wire.vsockHeld file)
  unfold Contracts.Wire.vsockHeld heldSocket
  repeat' reads_step
  all_goals rintro _ _ _ ⟨⟩; rfl

theorem getPipeReads (file : OpenFileId) :
    Reads ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.getPipe) file) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.getPipe))))
  repeat' reads_step

theorem pipeOfReads (id : PipeId) :
    Reads ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.pipeOf) id) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.pipeOf))))
  repeat' reads_step

local macro "others_cwalk" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible apply CSafe.currentBind
  | with_reducible refine CSafe.seqSignal _ (fun _ => ?_)
  | with_reducible apply CSafe.signal
  | with_reducible refine CSafe.seqRead Reads.getState (fun _ => ?_)
  | with_reducible refine CSafe.seqRead Reads.task (fun _ => ?_)
  | with_reducible refine CSafe.seqRead Reads.answer (fun _ => ?_)
  | with_reducible refine CSafe.seqRead (heldReads _) (fun _ => ?_)
  | with_reducible refine CSafe.seqRead (pipeOfReads _) (fun _ => ?_)
  | with_reducible refine CSafe.seqRead (getPipeReads _) (fun _ => ?_)
  | with_reducible apply CSafe.branch
  | (((with_reducible apply CSafe.of_safe) <;> (repeat' others_walk)) <;> done)
  | others_walk)

theorem socketWait (it : SocketTransfer) (wait : VsockWait) : OSafe base
    ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.waitFor) it wait) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Socket.Vsock `LinuxUser.Syscalls.Socket.Vsock.waitFor))))
  repeat' others_walk

theorem resumeReceive (it : SocketTransfer) (intr : Bool) :
    OSafe base (Vsock.resumeTransfer it false intr) := by
  have count : OSafe base readCount := by unfold readCount; repeat' others_walk
  have receive : OSafe base (Vsock.receive it true) := by
    unfold Vsock.receive
    repeat' first | with_reducible apply socketWait | with_reducible exact count | others_walk
  unfold Vsock.resumeTransfer
  simp only [Bool.false_eq_true, ite_false]
  repeat' first | with_reducible exact receive | others_walk

theorem brokenPipe (n : Nat) (flags : BitVec 32) : CSafe base (Stream.brokenPipe n flags) := by
  unfold Stream.brokenPipe
  repeat' others_cwalk

theorem resumeSend (it : SocketTransfer) (intr : Bool) :
    CSafe base (Vsock.resumeTransfer it true intr) := by
  have dropped {α : Type} {op : SysM α} (keeps : OSafe base op) : OSafe base (discard op) := by
    show OSafe base (op >>= fun _ => pure PUnit.unit); repeat' first | exact keeps | others_walk
  have peek (m) : OSafe base (peekAnswers m) := by unfold peekAnswers; repeat' others_walk
  have gather (buffers n) : OSafe base (Message.gather buffers n) := by
    unfold Message.gather
    repeat' first | with_reducible exact peek _ | with_reducible apply dropped | others_walk
  have send : CSafe base (Vsock.send it) := by
    unfold Vsock.send
    repeat' first
      | with_reducible apply brokenPipe
      | with_reducible refine CSafe.seqSafe (brokenPipe _ _) (fun _ => ?_)
      | with_reducible apply gather
      | with_reducible apply socketWait
      | (((with_reducible apply CSafe.of_safe) <;> (repeat' first
          | with_reducible apply gather | with_reducible apply socketWait | others_walk)) <;> done)
      | others_cwalk
  unfold Vsock.resumeTransfer
  simp only [ite_true]
  repeat' first | with_reducible exact send | others_cwalk


/-- The write pass reads its failure choice (lean-x86): a peek, then a discarded
answer. Neither changes the kernel. -/
private theorem pipeDrop {α : Type} {op : SysM α} (keeps : Reads op) : Reads (discard op) := by
  show Reads (op >>= fun _ => pure PUnit.unit); repeat' first | exact keeps | reads_step

private theorem pipePeek (n : Nat) : Reads (peekAnswers n) := by unfold peekAnswers; repeat' reads_step

private theorem pipeWriteChoice (chunks : Nat) : Reads (LinuxUser.Syscalls.Pipe.WriteChoice.read chunks) := by
  unfold LinuxUser.Syscalls.Pipe.WriteChoice.read
  repeat' first | with_reducible exact pipePeek _ | with_reducible apply pipeDrop | reads_step

set_option maxHeartbeats 1500000 in
theorem resumePipeWrite (file : OpenFileId) (buffers : List UserBuffer) (n written : Nat) :
    CSafe base (Pipe.resumeWrite file buffers n written) := by
  have pass (opened id first) : CSafe base ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.writePass)
      file opened id buffers n written first) := by
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.writePass))))
    repeat' first | with_reducible refine CSafe.seqRead (pipeWriteChoice _) (fun _ => ?_) | others_cwalk
  unfold Pipe.resumeWrite
  repeat' first | with_reducible apply pass | others_cwalk

end ResumeOthers

/-! ## One chosen body -/

theorem wait_others {c last : Context} {target status usage out}
    (ran : (Wait4.resume target status usage).run c = .ok (out,last)) : OtherRows c.kernel last.kernel := by
  cases Procs.WaitCall.scan ran with
  | unchanged v same => rw [same]; exact .refl _
  | parked blockRun => exact OtherRows.setter (SetterFrame.blocking _ blockRun)
  | reaped v caller pid g usage _ _ _ _ copies => exact (OtherRows.reap _ _ _ _).trans (OtherRows.memory copies)

/-- The chosen body of a gate wait of PID 1, run with PID 1 current, keeps `OtherRows base`. -/
theorem body_others {base : KernelData} {t e wait body} {c mid : Context} {out}
    (gate : GateWait wait) (pick : Resume.ChosenBody pid1 t e wait body)
    (h : OHold base c.kernel) (sel : c.kernel.current = some pid1)
    (ran : body.run c = .ok (out,mid)) : OtherRows base mid.kernel := by
  have viaO {op : SysM Outcome} (s : OSafe base op) (ran : op.run c = .ok (out,mid)) :
      OtherRows base mid.kernel := (s h ran).1
  have viaC {op : SysM Outcome} (s : CSafe base op) (ran : op.run c = .ok (out,mid)) :
      OtherRows base mid.kernel := (s h sel ran).1
  have viaSetter {op : SysM Outcome} (fr : SetterFrame.Action op) (ran : op.run c = .ok (out,mid)) :
      OtherRows base mid.kernel := h.1.trans (OtherRows.setter (fr ran))
  cases wait <;> try exact False.elim gate
  case socket w =>
    cases w <;> try exact False.elim gate
    rename_i w
    cases w with
    | connect =>
      cases pick <;> rename_i eq <;> cases eq <;> exact viaSetter (SetterFrame.VsockCall.resume _ _) ran
    | send => cases pick <;> rename_i eq <;> cases eq <;> exact viaC (ResumeOthers.resumeSend _ _) ran
    | receive => cases pick <;> rename_i eq <;> cases eq <;> exact viaO (ResumeOthers.resumeReceive _ _) ran
  case pipeRead | pipeReadv =>
    cases pick with
    | signal eq => cases eq
    | interrupt eq => cases eq; exact viaSetter (SetterFrame.PipeIO.interrupt_read _) ran
    | retry eq => cases eq; exact viaSetter (SetterFrame.PipeIO.resume_read _ _ _) ran
  case pipeWrite | pipeWritev =>
    cases pick with
    | signal eq => cases eq
    | interrupt eq => cases eq; exact viaSetter (SetterFrame.PipeIO.interrupt_write _ _) ran
    | retry eq => cases eq; exact viaC (ResumeOthers.resumePipeWrite _ _ _ _) ran
  case child =>
    cases pick with
    | signal eq => cases eq
    | interrupt eq => cases eq; cases ran; exact h.1
    | retry eq => cases eq; exact h.1.trans (wait_others ran)
  case pause => cases pick <;> rename_i eq <;> cases eq <;> cases ran <;> exact h.1
  case sleep =>
    cases pick with
    | signal eq => cases eq
    | interrupt eq => cases eq; exact viaSetter (SetterFrame.ClockRead.sleep_interrupt _) ran
    | retry eq => cases eq; exact viaSetter (SetterFrame.ClockRead.sleep_resume _) ran

/-! ## The resume step -/

/-- A returning caller that was not exiting keeps its signal view: `returnedTask` changes only
its phase (to interrupted or parked) and restart block. -/
private theorem returned_view {task : Task} {entry wait value} (alive : task.exitWork = none) :
    taskSignalView (Resume.returnedTask task entry wait value) = taskSignalView task := by
  have gone : (Resume.returnedTask task entry wait value).exitWork = none := by
    unfold Resume.returnedTask Task.exitWork
    cases Errno.restartCode? value <;> rfl
  unfold taskSignalView
  rw [gone, alive]
  rfl

/-- The kernel in which PID 1's chosen body runs. -/
theorem started_others {base k : KernelData} {t e w}
    (prior : OtherRows base k) (masks : MaskSteps.Rows k) (ready : Files.DeliveryReady k)
    (row : k.task? pid1 = some t) (phase : t.phase = .blocked e w) :
    OHold base (Resume.started k pid1 t e) := by
  refine ⟨(prior.trans (OtherRows.tables (u := {k with current := some pid1}) rfl rfl)).trans
    (OtherRows.set_pid1 _ _), ?_, ?_⟩
  · apply (masks.tables (u := {k with current := some pid1}) rfl rfl).set row
    exact ⟨id,(fun _ => by simp [Task.exitWork,phase]),fun _ _ mem _ => mem⟩
  · exact (privconst% ProvableZdr.Gate.Proof.Machine.ChildResume ProvableZdr.Gate.Proof.Resume.started_ready) row ready

theorem traced_others {base k u : KernelData} {t e wait}
    (prior : OtherRows base k) (masks : MaskSteps.Rows k) (ready : Files.DeliveryReady k)
    (socks : OnlyVsockSockets k)
    (row : k.task? pid1 = some t) (phase : t.phase = .blocked e wait) (gate : GateWait wait)
    (trace : Resume.RetryTrace k u pid1 t e wait) : OtherRows base u := by
  cases trace with
  | @intro body c mid out committed es pick src ran rec release =>
    have hold := started_others prior masks ready row phase
    have sel : (Resume.started k pid1 t e).current = some pid1 := rfl
    rw [← src] at hold sel
    have acted := body_others gate pick hold sel ran
    have license := (privconst% ProvableZdr.Gate.Proof.Machine.Fields.MasksResume
      ProvableZdr.Gate.Proof.MaskSteps.release_ok) gate pick hold.2.2 (src ▸ socks) ran
    have recorded : OtherRows base committed := by
      cases rec with
      | returns tid' task value current hit =>
        -- `Recorded.returns` has no phase premise; the caller is not exiting by
        -- `returns_live`, as the started task is not.
        have live := LinuxLemmas.ResumeCurrent.returns_live gate pick.chosen (fun t' sel => by
          rw [src] at sel
          have now : (Resume.started k pid1 t e).currentTask? = some {t with phase := .syscall e} := by
            unfold KernelData.currentTask?
            simp [Resume.started, task?_setTask]
          cases now.symm.trans sel
          rfl) ran
        have alive : task.exitWork = none := live task (by
          unfold KernelData.currentTask?
          change mid.kernel.current.bind mid.kernel.task? = _
          rw [current]
          exact hit)
        exact acted.trans (OtherRows.set_view hit _ (returned_view alive))
      | blocked | exits => exact acted
    let final := {committed with current := Resume.restoredSelection k committed out}
    have moved : Resume.ReleaseOk wait.references final :=
      (privconst% ProvableZdr.Gate.Proof.Machine.ChildResume ProvableZdr.Gate.Proof.Resume.ReleaseOk.moved) license
        (by cases rec <;> rfl) (by cases rec <;> rfl)
    have order : Resume.ReleaseOk (wait.releaseOrder final.openFileHeld) final := by
      rcases moved with vsock | plain
      · exact .inl vsock
      · exact .inr (fun f mem => plain f
          ((privconst% ProvableZdr.Gate.Proof.Machine.ChildResume ProvableZdr.Gate.Proof.Resume.releaseOrder_sub) gate _ mem))
    have quiet := Resume.releaseMany order release
    exact (recorded.trans (OtherRows.tables (u := final) rfl rfl)).trans
      (OtherRows.tables quiet.tasks quiet.processes)

/-- A resume of PID 1 keeps `OtherRows` across the edge. -/
theorem resume_others {s u : KernelState} {es : List Event} {answers : List Syscalls.Answer}
    (mi : MachineInv s) (step : Engine.step P s (.resume pid1 answers) = .next u es) :
    OtherRows s.external u.external := by
  obtain ⟨r, ran, rfl⟩ := Resume.resume_cases step
  obtain ⟨_, facts⟩ := mi.procs
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  obtain ⟨v, last, body, kernel⟩ := Resume.run_value ran
  change OtherRows s.external r.kernel
  rw [kernel]
  unfold Syscalls.resume at body
  refine Installs.retry_fields (P := fun g => Quiet s.external g ∧ OnlyVsockSockets g)
    (Q := OtherRows s.external) (fun g id start count perm kind held => ?_) (fun held run => ?_)
    ⟨.refl _, mi.sockets⟩ body
  · refine ⟨held.1.trans (Quiet.grow g id start count perm kind), ?_⟩
    unfold StackGrowth.grow
    split <;> exact held.2
  · unfold withDriverReleaseOnCompletion at run
    have tail := Transfers.run_get_bind run
    split at tail
    rotate_left
    · cases tail
    obtain ⟨value, mid, act, tail⟩ := run_bind_ok tail
    have prior : OtherRows s.external _ := OtherRows.tables held.1.tasks held.1.processes
    have masks := (MaskSteps.Rows.of_fields mi.masks).tables held.1.tasks held.1.processes
    have safe := (Handled.of_quiet held.1).ready ready
    have waits := facts.waits.of_tasks held.1.tasks
    obtain ⟨t, e, w, found, phase, _, _, trace⟩ := Resume.resumeStep_trace safe held.2 (waits pid1) act
    have done_ := traced_others prior masks safe held.2 found phase (waits pid1 _ _ _ found phase) trace
    have tail := Transfers.run_get_bind tail
    split at tail
    · obtain ⟨_, c, sweep, fin⟩ := run_bind_ok tail
      cases fin
      have f := Resume.Quiets.driver _ sweep
      exact done_.trans (OtherRows.tables f.tasks f.processes)
    · cases tail; exact done_

theorem pid1ResumeOthers : Pid1ResumeOthers := by
  intro s u es answers mi step
  have rows := resume_others mi step
  exact ⟨rows.tasks, rows.groups⟩

end ProvableZdr.Gate.Proof.KfSigkill
