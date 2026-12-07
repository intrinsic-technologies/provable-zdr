import ProvableZdr.Gate.Proof.Sub.KfFields.SinkMiscRows
import ProvableZdr.Gate.Proof.Machine.VsockSendProtocols

/-! # The pipe table across the AF_VSOCK resume bodies

From a kernel ready for signal delivery (`Files.DeliveryReady`), the bodies a blocked AF_VSOCK
connect, send or receive runs when it resumes keep the pipe table (`RP`). The only step that is not
a plain socket edit is the `SIGPIPE` of a broken send: it is dropped, queued, or kills the caller's
group, and a group exit keeps the pipe table (`SinkRun.groupExit_pipes`). -/

namespace ProvableZdr.Gate.Proof.Sub.KfFields.SinkResumeVsock
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open ProvableZdr.Gate.Proof.Sub.CatalogFrames

set_option maxRecDepth 8000

/-- From a kernel ready for delivery, `op` keeps readiness and the pipe table. -/
def RP {α : Type} (op : SysM α) : Prop :=
  ∀ {ctx last : Context} {v : α}, Files.DeliveryReady ctx.kernel → op.run ctx = .ok (v, last) →
    Files.DeliveryReady last.kernel ∧ PipesEq ctx.kernel last.kernel

namespace RP

theorem of {α : Type} {op : SysM α} (a : ProvableZdr.Gate.Proof.Walk.Action op)
    (p : ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.Act PipesEq op) : RP op :=
  fun ready ran => ⟨(a ran).ready ready, p ran⟩

theorem ret {α : Type} (x : α) : RP (pure x : SysM α) := by
  rintro _ _ _ ready ⟨⟩
  exact ⟨ready, rfl⟩

theorem stop {α : Type} (e : Stop) : RP (throw e : SysM α) := by
  rintro _ _ _ _ ⟨⟩

theorem get : RP (get : SysM Context) := by
  rintro _ _ _ ready ⟨⟩
  exact ⟨ready, rfl⟩

theorem seq {α β : Type} {op : SysM α} {f : α → SysM β} (first : RP op) (tail : ∀ x, RP (f x)) :
    RP (op >>= f) := by
  intro ctx last v ready ran
  obtain ⟨x, mid, early, late⟩ := ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.run_bind_ok ran
  obtain ⟨r1, p1⟩ := first ready early
  obtain ⟨r2, p2⟩ := tail x r1 late
  exact ⟨r2, Eq.trans p2 p1⟩

theorem branch {α : Type} (guard : Prop) [Decidable guard] (a b : SysM α) (yes : RP a) (no : RP b) :
    RP (if guard then a else b) := by
  split <;> assumption

theorem rangeLoop {α : Type} (r : Std.Legacy.Range) (b : α) (f : Nat → α → SysM (ForInStep α))
    (each : ∀ x y, RP (f x y)) : RP (forIn r b f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  generalize List.range' r.start r.size r.step = xs
  induction xs generalizing b with
  | nil => simp only [List.forIn_nil]; apply ret
  | cons x xs ih =>
    rw [List.forIn_cons]
    apply seq (each x b)
    rintro (v | v)
    · apply ret
    · apply ih

end RP

/-! ## Pipe-table leaves -/

set_option maxHeartbeats 8000000 in
theorem pe_held (file : OpenFileId) : ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.Act PipesEq
    ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.held) file) := by
  refine ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.Act.of_from fun _ => ?_
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Socket.Vsock `LinuxUser.Syscalls.Socket.Vsock.held))))
  repeat' hwalk

set_option maxHeartbeats 8000000 in
theorem pe_setState (id : SocketId) (st : Socket.VsockState) : ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.Act PipesEq
    ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.setState) id st) := by
  refine ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.Act.of_from fun _ => ?_
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Socket.Vsock `LinuxUser.Syscalls.Socket.Vsock.setState))))
  repeat' hwalk

set_option maxHeartbeats 8000000 in
theorem pe_waitFor (iter : SocketTransfer) (w : VsockWait) : ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.Act PipesEq
    ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.waitFor) iter w) := by
  refine ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.Act.of_from fun _ => ?_
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Socket.Vsock `LinuxUser.Syscalls.Socket.Vsock.waitFor))))
  unfold Socket.Stream.stopped
  repeat' hwalk

set_option maxHeartbeats 8000000 in
theorem pe_gather (bs : List UserBuffer) (n : Nat) :
    ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.Act PipesEq (Socket.Message.gather bs n) :=
  ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.Act.of_from fun _ => by repeat' hwalk

set_option maxHeartbeats 8000000 in
theorem pe_emit (id : SocketId) (out : Socket.NetworkOutput) :
    ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.Act PipesEq (Socket.Network.emit id out) :=
  ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.Act.of_from fun _ => by repeat' hwalk

set_option maxHeartbeats 8000000 in
theorem pe_errors (errors : List Errno) :
    ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.Act PipesEq (readErrorAnswer? errors) :=
  ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.Act.of_from fun _ => by repeat' hwalk

set_option maxHeartbeats 8000000 in
theorem pe_current : ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.Act PipesEq getCurrent :=
  ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.Act.of_from fun _ => by repeat' hwalk

set_option maxHeartbeats 8000000 in
theorem pe_task : ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.Act PipesEq getCurrentTask :=
  ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.Act.of_from fun _ => by repeat' hwalk

set_option maxHeartbeats 8000000 in
theorem pe_receive (iter : SocketTransfer) (resuming : Bool) :
    ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.Act PipesEq (Socket.Vsock.receive iter resuming) :=
  ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.Act.of_from fun _ => by repeat' hwalk

/-! ## The `SIGPIPE` of a broken send -/

/-- A fatal signal in a kernel ready for delivery keeps the pipe table: it fails for init and
otherwise starts the group's exit (`SinkMiscRows.KillRow`). -/
theorem fatal_pipes {ctx last : Context} {pid status value} (ready : Files.DeliveryReady ctx.kernel)
    (ran : (Exit.fatal pid status).run ctx = .ok (value, last)) : last.kernel.pipes = ctx.kernel.pipes := by
  by_cases init : pid = .namespaceInit
  · subst pid
    unfold Exit.fatal at ran
    simp only [StateT.run_bind, StateT.run_get, pure_bind, Files.check_init_exit_eq, ready.root] at ran
    contradiction
  have permitted : pid.requireNotGlobalInit ctx.kernel.hostFacts.nestedPidNamespace = .ok () := by
    simp [ProcessId.requireNotGlobalInit, init]
  cases group : ctx.kernel.process? pid with
  | some g =>
    obtain ⟨t, found, identity⟩ := Option.map_eq_some_iff.mp ready.init
    have peer := ChildKept.fewer_threads found (fun eq => init (eq.symm.trans identity))
    rw [fatal_run_with_peer status group (Nat.ne_of_lt peer) permitted] at ran
    cases ran
    exact SinkRun.groupExit_pipes _ _ _ _ _
  | none =>
    unfold Exit.fatal at ran
    simp only [StateT.run_bind, StateT.run_get, pure_bind, Files.check_init_exit_eq, permitted,
      liftRequire, StateT.run_pure, Files.commit_group_eq, group] at ran
    contradiction

theorem signal (tid : Tid) (task : Task) : RP (Tkill.send tid task Signal.SIGPIPE Signal.SI_USER) := by
  intro ctx last value ready ran
  have rows := (ProvableZdr.Gate.Proof.Walk.Ends.signal ready tid task Signal.SIGPIPE Signal.SI_USER
    (.refl _) ran).1
  refine ⟨rows.ready ready, ?_⟩
  unfold Tkill.send at ran
  obtain ⟨delivery, mid, prep, tail⟩ := ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.run_bind_ok ran
  have kernel := io_prepare_kernel (Or.inl rfl) tid task Signal.SI_USER ctx mid delivery prep
  cases delivery with
  | dropped result =>
    cases tail
    unfold PipesEq
    rw [kernel]
  | queued info =>
    obtain ⟨_, next, queued, done_⟩ := ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.run_bind_ok tail
    cases done_
    cases queued
    unfold PipesEq
    rw [← kernel]
    first | rfl | (unfold KernelData.modifyTask; first | rfl | (split <;> rfl))
  | fatal =>
    obtain ⟨caller, next, read, body⟩ := ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.run_bind_ok tail
    obtain ⟨same, _⟩ := run_getCurrentTask read
    change (Exit.fatal caller.process _).run _ = _ at body
    have readyNext : Files.DeliveryReady next.kernel := by rw [same, kernel]; exact ready
    unfold PipesEq
    rw [fatal_pipes readyNext body, same, kernel]

theorem broken (n : Nat) (flags : BitVec 32) : RP (Socket.Stream.brokenPipe n flags) := by
  unfold Socket.Stream.brokenPipe
  repeat' first
    | dsimp only
    | with_reducible apply signal
    | exact RP.of ProvableZdr.Gate.Proof.Walk.current pe_current
    | exact RP.of ProvableZdr.Gate.Proof.Walk.task pe_task
    | apply RP.ret
    | apply RP.branch
    | refine RP.seq ?_ (fun _ => ?_)
    | split

theorem waitFor (iter : SocketTransfer) (w : VsockWait) :
    RP ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.waitFor) iter w) :=
  RP.of (fun ran => ((privconst% ProvableZdr.Gate.Proof.Machine.ChildTransfers
    ProvableZdr.Gate.Proof.Transfers.vsockWait) iter w ran).1) (pe_waitFor iter w)

set_option maxHeartbeats 4000000 in
theorem send (iter : SocketTransfer) : RP (Socket.Vsock.send iter) := by
  unfold Socket.Vsock.send
  repeat' first
    | dsimp only
    | with_reducible apply broken
    | with_reducible apply waitFor
    | with_reducible exact RP.of (ProvableZdr.Gate.Proof.Transfers.vsockHeld _) (pe_held _)
    | with_reducible exact RP.of (ProvableZdr.Gate.Proof.Transfers.messageGather _ _) (pe_gather _ _)
    | with_reducible exact RP.of (ProvableZdr.Gate.Proof.Handlers.vsockSetState ..) (pe_setState ..)
    | with_reducible exact RP.of (ProvableZdr.Gate.Proof.Handlers.inetEmit ..) (pe_emit ..)
    | with_reducible exact RP.of (ProvableZdr.Gate.Proof.Walk.errors _) (pe_errors _)
    | with_reducible refine RP.rangeLoop _ _ _ (fun _ _ => ?_)
    | apply RP.ret
    | apply RP.stop
    | exact RP.get
    | apply RP.branch
    | refine RP.seq ?_ (fun _ => ?_)
    | split

theorem receive (iter : SocketTransfer) (resuming : Bool) : RP (Socket.Vsock.receive iter resuming) :=
  RP.of (fun ran => (ProvableZdr.Gate.Proof.Transfers.vsockReceive iter resuming ran).1) (pe_receive iter resuming)

/-- The resume body of a blocked AF_VSOCK send or receive. -/
theorem resumeTransfer (iter : SocketTransfer) (sending interrupt : Bool) :
    RP (Socket.Vsock.resumeTransfer iter sending interrupt) := by
  unfold Socket.Vsock.resumeTransfer
  unfold Socket.Stream.stopped
  repeat' first
    | dsimp only
    | with_reducible apply send
    | with_reducible apply receive
    | with_reducible exact RP.of (ProvableZdr.Gate.Proof.Transfers.vsockHeld _) (pe_held _)
    | exact RP.of ProvableZdr.Gate.Proof.Walk.task pe_task
    | apply RP.ret
    | apply RP.stop
    | apply RP.branch
    | refine RP.seq ?_ (fun _ => ?_)
    | split

set_option maxHeartbeats 8000000 in
/-- The resume body of a blocked AF_VSOCK connect keeps the pipe table. -/
theorem pe_resumeConnect (file : OpenFileId) (interrupt : Bool) :
    ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.Act PipesEq (Socket.Vsock.resumeConnect file interrupt) :=
  ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.Act.of_from fun _ => by repeat' hwalk

end ProvableZdr.Gate.Proof.Sub.KfFields.SinkResumeVsock
