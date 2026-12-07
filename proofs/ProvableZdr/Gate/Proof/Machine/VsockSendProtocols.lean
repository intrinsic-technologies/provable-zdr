import ProvableZdr.Gate.Proof.Machine.ChildTransfers
import ProvableZdr.Gate.Proof.Files.VsockReceive
import ProvableZdr.Gate.Proof.ProcFrames

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Socket
open Walk Transfers

namespace Resume

/-- Socket families across one retry from a kernel with a live init and default dispositions. -/
def ReadyProtocols {α} (op : SysM α) : Prop :=
  ∀ {ctx last value}, Files.DeliveryReady ctx.kernel → OnlyVsockSockets ctx.kernel →
    op.run ctx = .ok (value, last) → Files.DeliveryReady last.kernel ∧ OnlyVsockSockets last.kernel

namespace ReadyProtocols

private theorem action {α} {op : SysM α} (rows : Action op) (protocols : Files.PreservesProtocols op) :
    ReadyProtocols op :=
  fun ready sockets ran => ⟨(rows ran).ready ready, protocols sockets ran⟩

private theorem pureVal {α} (x : α) : ReadyProtocols (pure x : SysM α) := by
  rintro _ _ _ ready sockets ⟨⟩
  exact ⟨ready, sockets⟩

private theorem stop {α} (err : Stop) : ReadyProtocols (throw err : SysM α) := by
  rintro _ _ _ _ _ ⟨⟩

private theorem seq {α β} {op : SysM α} {f : α → SysM β} (first : ReadyProtocols op)
    (tail : ∀ x, ReadyProtocols (f x)) : ReadyProtocols (op >>= f) := by
  intro ctx last value ready sockets ran
  obtain ⟨x, mid, early, late⟩ := run_bind_ok ran
  obtain ⟨next, families⟩ := first ready sockets early
  exact tail x next families late

private theorem branch {α} (guard : Prop) [Decidable guard] (a b : SysM α)
    (yes : ReadyProtocols a) (no : ReadyProtocols b) :
    ReadyProtocols (if guard then a else b) := by
  split <;> assumption

private theorem rangeLoop {α} (r : Std.Legacy.Range) (b : α) (f : Nat → α → SysM (ForInStep α))
    (each : ∀ x y, ReadyProtocols (f x y)) : ReadyProtocols (forIn r b f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  generalize List.range' r.start r.size r.step = xs
  induction xs generalizing b with
  | nil => simp only [List.forIn_nil]; apply pureVal
  | cons x xs ih =>
    rw [List.forIn_cons]
    apply seq (each x b)
    rintro (v | v)
    · apply pureVal
    · apply ih

private theorem gather (buffers count) : Files.PreservesProtocols (Message.gather buffers count) :=
  Files.PreservesProtocols.any _

private theorem signal (tid : Tid) (task : Task) : ReadyProtocols
    (Tkill.send tid task Signal.SIGPIPE Signal.SI_USER) := by
  intro ctx last value ready sockets ran
  exact ⟨(Walk.Ends.signal ready tid task Signal.SIGPIPE Signal.SI_USER (.refl _) ran).1.ready ready,
    Files.only_vsock_sockets _⟩

private theorem broken (n : Nat) (flags : BitVec 32) : ReadyProtocols (Stream.brokenPipe n flags) := by
  unfold Stream.brokenPipe
  repeat' first
    | dsimp only
    | with_reducible apply signal
    | exact action Walk.current Files.PreservesProtocols.current
    | exact action Walk.task Files.PreservesProtocols.task
    | apply pureVal
    | apply branch
    | refine seq ?_ (fun _ => ?_)
    | split

private theorem waitFor (iter reason) : ReadyProtocols
    ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.waitFor) iter reason) :=
  action (fun ran => ((privconst% ProvableZdr.Gate.Proof.Machine.ChildTransfers
    ProvableZdr.Gate.Proof.Transfers.vsockWait) iter reason ran).1)
    (Files.PreservesProtocols.any _)

set_option maxHeartbeats 2000000 in
theorem send (iter : SocketTransfer) : ReadyProtocols (Vsock.send iter) := by
  unfold Vsock.send
  repeat' first
    | dsimp only
    | with_reducible apply broken
    | with_reducible apply waitFor
    | with_reducible exact action (vsockHeld _) (Files.PreservesProtocols.held _)
    | with_reducible exact action (messageGather _ _) (gather _ _)
    | with_reducible exact action (Handlers.vsockSetState ..) (Files.PreservesProtocols.setState ..)
    | with_reducible exact action (Handlers.inetEmit ..) (Files.PreservesProtocols.emit ..)
    | with_reducible exact action (Walk.errors _) (Files.PreservesProtocols.readError _)
    | with_reducible refine rangeLoop _ _ _ (fun _ _ => ?_)
    | apply pureVal
    | apply stop
    | apply branch
    | refine seq ?_ (fun _ => ?_)
    | split

/-- An interrupt checks the current task. The retry itself runs the measured send operation. -/
theorem resumeSend (iter : SocketTransfer) (interrupt : Bool) :
    ReadyProtocols (Vsock.resumeTransfer iter true interrupt) := by
  unfold Vsock.resumeTransfer
  repeat' first
    | dsimp only
    | simp only [ite_true]
    | exact action Walk.task Files.PreservesProtocols.task
    | with_reducible exact action (vsockHeld _) (Files.PreservesProtocols.held _)
    | with_reducible apply send
    | apply pureVal
    | apply stop
    | apply branch
    | refine seq ?_ (fun _ => ?_)
    | split

end ReadyProtocols
end Resume
end ProvableZdr.Gate.Proof
