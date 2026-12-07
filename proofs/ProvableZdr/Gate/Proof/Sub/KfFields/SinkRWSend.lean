import ProvableZdr.Gate.Proof.Sub.KfFields.SinkDispatch
import ProvableZdr.Gate.Proof.Sub.KfFields.SinkRun
import ProvableZdr.Gate.Proof.Machine.ChildTransfers
import ProvableZdr.Gate.Proof.Files.VsockTransfer
import ProvableZdr.Gate.Proof.Files.FatalFrame

/-! # The pipe table across a socket transfer

In a kernel whose sockets are all AF_VSOCK, a socket transfer runs the AF_VSOCK path. A receive
keeps the pipe table (`socketReceive_pipes`). A send keeps it too from a kernel that is ready for
default delivery (`socketSend_pipes`): a broken stream sends the caller `SIGPIPE`, whose fatal
path exits a group other than init's (`fatal_pipes`, a group exit keeps the pipes), since init's
own exit is refused. The walk carries readiness along (`RP`). -/

namespace ProvableZdr.Gate.Proof.Sub.KfFields.SinkRWSend
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open ProvableZdr.Gate.Proof.Quiet ProvableZdr.Gate.Proof.Quiet.Handlers
open ProvableZdr.Gate.Proof.Sub.CatalogFrames
open SinkRead (from_run)

set_option maxRecDepth 8000

/-- `Exit.fatal` from a kernel ready for default delivery keeps the pipe table. -/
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

/-! ## Readiness and the pipe table -/

/-- From a ready kernel: a ready kernel with the same pipes. -/
def RP (k u : KernelData) : Prop := Files.DeliveryReady k → Files.DeliveryReady u ∧ u.pipes = k.pipes

instance : Pre RP where
  refl _ r := ⟨r, rfl⟩
  trans ab bc r := ⟨(bc (ab r).1).1, (bc (ab r).1).2.trans (ab r).2⟩

theorem RP.of_action {α : Type} {op : SysM α} (a : ProvableZdr.Gate.Proof.Walk.Action op)
    (p : ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.Act PipesEq op) :
    ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.Act RP op :=
  fun ran ready => ⟨(a ran).ready ready, p ran⟩

theorem RP.of_reads {α : Type} {op : SysM α} (r : ProvableZdr.Gate.Proof.Walk.Reads op) :
    ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.Act RP op :=
  fun ran ready => by rw [r ran]; exact ⟨ready, rfl⟩

set_option quotPrecheck false
local notation "VsockHeld" => privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.held
local notation "VsockSetState" => privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.setState
local notation "VsockWaitFor" => privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.waitFor

set_option maxHeartbeats 4000000 in
theorem rp_held (file : OpenFileId) : ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.Act RP (VsockHeld file) :=
  RP.of_action (ProvableZdr.Gate.Proof.Transfers.vsockHeld file)
    (ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.Act.of_from fun _ => by repeat' hwalk)

set_option maxHeartbeats 4000000 in
theorem rp_setState (id : SocketId) (st : Socket.VsockState) :
    ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.Act RP (VsockSetState id st) :=
  RP.of_action (ProvableZdr.Gate.Proof.Handlers.vsockSetState id st)
    (ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.Act.of_from fun _ => by repeat' hwalk)

set_option maxHeartbeats 4000000 in
theorem rp_gather (buffers : List UserBuffer) (count : Nat) :
    ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.Act RP (Socket.Message.gather buffers count) :=
  RP.of_action (ProvableZdr.Gate.Proof.Transfers.messageGather buffers count)
    (ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.Act.of_from fun _ => by repeat' hwalk)

theorem rp_emit (id : SocketId) (out : Socket.NetworkOutput) :
    ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.Act RP (Socket.Network.emit id out) :=
  RP.of_action (ProvableZdr.Gate.Proof.Handlers.inetEmit id out) (by rintro _ _ _ ⟨⟩; rfl)

theorem rp_errors (es : List Errno) : ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.Act RP (readErrorAnswer? es) :=
  RP.of_reads (ProvableZdr.Gate.Proof.Walk.Reads.errors es)

private theorem waitYields (iter : SocketTransfer) (wait : VsockWait) :
    ProvableZdr.Gate.Proof.Walk.Yields (VsockWaitFor iter wait) ProvableZdr.Gate.Proof.Walk.NoRestore := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Socket.Vsock `LinuxUser.Syscalls.Socket.Vsock.waitFor))))
  unfold Socket.Stream.stopped
  repeat' first
    | with_reducible exact ProvableZdr.Gate.Proof.Walk.task
    | yields_step
    | walk_step

set_option maxHeartbeats 4000000 in
theorem rp_waitFor (iter : SocketTransfer) (wait : VsockWait) :
    ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.Act RP (VsockWaitFor iter wait) :=
  RP.of_action (fun ran => (waitYields iter wait ran).1)
    (ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.Act.of_from fun _ => by repeat' hwalk)

set_option maxHeartbeats 4000000 in
/-- `SIGPIPE` to a thread of the caller's group, from a ready kernel. -/
theorem rp_tkill (target : Tid) (receiver : Task) (code : BitVec 32) :
    ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.Act RP (Tkill.send target receiver Signal.SIGPIPE code) := by
  intro ctx last out ran ready
  refine ⟨((ProvableZdr.Gate.Proof.Walk.Ends.signal ready target receiver _ code)
    (ProvableZdr.Gate.Proof.Handled.refl _) ran).1.ready ready, ?_⟩
  unfold Tkill.send at ran
  obtain ⟨del, mid, prep, rest⟩ := ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.run_bind_ok ran
  have ready1 := (ProvableZdr.Gate.Proof.Walk.prepare target receiver _ code prep).ready ready
  have p1 : PipesEq ctx.kernel mid.kernel := from_run (R := PipesEq) (by repeat' hwalk) prep
  have p1' : mid.kernel.pipes = ctx.kernel.pipes := p1
  cases del with
  | dropped r => cases rest; exact p1'
  | fatal =>
    dsimp only at rest
    unfold SendSignal.killCaller at rest
    obtain ⟨t, c2, gt, rest2⟩ := ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.run_bind_ok rest
    have e2 : c2.kernel = mid.kernel := ProvableZdr.Gate.Proof.Walk.Reads.task gt
    have r2 : Files.DeliveryReady c2.kernel := e2 ▸ ready1
    rw [fatal_pipes r2 rest2, e2, p1']
  | queued info =>
    dsimp only at rest
    obtain ⟨_, c2, q, rest2⟩ := ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.run_bind_ok rest
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj rest2)
    have p2 : PipesEq mid.kernel c2.kernel := from_run (R := PipesEq) (by repeat' hwalk) q
    have p2' : c2.kernel.pipes = mid.kernel.pipes := p2
    rw [p2', p1']

local macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| first
    | with_reducible exact ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.From.of_act (rp_held _)
    | with_reducible exact ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.From.of_act (rp_setState _ _)
    | with_reducible exact ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.From.of_act (rp_gather _ _)
    | with_reducible exact ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.From.of_act (rp_emit _ _)
    | with_reducible exact ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.From.of_act (rp_errors _)
    | with_reducible exact ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.From.of_act (rp_waitFor _ _)
    | with_reducible exact ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.From.of_act (rp_tkill _ _ _))

set_option maxHeartbeats 8000000 in
theorem rp_brokenPipe (completed : Nat) (flags : BitVec 32) :
    ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.Act RP (Socket.Stream.brokenPipe completed flags) :=
  ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.Act.of_from fun _ => by repeat' hwalk

local macro_rules
  | `(tactic| hwalk_lemma) => `(tactic|
    with_reducible exact ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.From.of_act (rp_brokenPipe _ _))

/-! ## Range loops (as `SealWalk`'s) -/

theorem forIn'List {R : KernelData → KernelData → Prop} [Pre R] {k : KernelData} {α β : Type} :
    ∀ (xs : List α) (init : β) (f : (a : α) → a ∈ xs → β → SysM (ForInStep β)),
      (∀ a h b, ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.From R k (f a h b)) →
        ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.From R k (forIn' xs init f)
  | [], init, f, _ => by rw [List.forIn'_nil]; exact ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.From.ret _
  | x :: xs, init, f, hf => by
    rw [List.forIn'_cons]
    refine ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.From.seq (hf _ _ _) fun step => ?_
    cases step with
    | done b => exact ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.From.ret b
    | yield b => exact forIn'List xs b _ (fun a h b => hf _ _ _)

theorem forIn'Range {R : KernelData → KernelData → Prop} [Pre R] {k : KernelData} {β : Type}
    (r : Std.Legacy.Range) (init : β) (f : (a : Nat) → a ∈ r → β → SysM (ForInStep β))
    (hf : ∀ a h b, ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.From R k (f a h b)) :
    ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.From R k (Std.Legacy.Range.forIn' r init f) := by
  change ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.From R k (forIn' r init f)
  rw [Std.Legacy.Range.forIn'_eq_forIn'_range']
  exact forIn'List _ _ _ (fun _ _ _ => hf _ _ _)

theorem forInRange {R : KernelData → KernelData → Prop} [Pre R] {k : KernelData} {β : Type}
    (r : Std.Legacy.Range) (init : β) (f : Nat → β → SysM (ForInStep β))
    (hf : ∀ a b, ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.From R k (f a b)) :
    ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.From R k (forIn r init f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.From.forIn _ _ _ hf

local macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| first
    | with_reducible refine forInRange _ _ _ (fun _ _ => ?_)
    | with_reducible refine forIn'Range _ _ _ (fun _ _ _ => ?_))

set_option maxHeartbeats 8000000 in
theorem rp_vsockSend (iter : SocketTransfer) :
    ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.Act RP (Socket.Vsock.send iter) :=
  ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.Act.of_from fun _ => by repeat' hwalk

local macro_rules
  | `(tactic| hwalk_lemma) => `(tactic|
    with_reducible exact ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.From.of_act (rp_vsockSend _))

set_option maxHeartbeats 4000000 in
/-- A socket send in a ready kernel whose sockets are all AF_VSOCK keeps the pipe table. -/
theorem socketSend_pipes (iter : SocketTransfer) (addressed : Bool)
    {ctx last : Context} {out : Syscalls.Outcome} (sockets : OnlyVsockSockets ctx.kernel)
    (ready : Files.DeliveryReady ctx.kernel)
    (ran : (Socket.Transfer.send iter addressed).run ctx = .ok (out, last)) :
    PipesEq ctx.kernel last.kernel := by
  unfold Socket.Transfer.send at ran
  obtain ⟨⟨id, sock⟩, mid, held, tail⟩ := ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.run_bind_ok ran
  obtain ⟨rfl, st, kind⟩ := Files.held_socket_protocol sockets held
  dsimp only at tail
  -- The single-arm `.vsock` match leaves no case split (lean-x86)
  try simp only [kind] at tail
  exact ((from_run (R := RP) (by repeat' hwalk) tail) ready).2

end ProvableZdr.Gate.Proof.Sub.KfFields.SinkRWSend
