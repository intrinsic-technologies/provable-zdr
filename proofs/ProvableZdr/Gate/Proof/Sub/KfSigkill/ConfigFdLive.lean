import ProvableZdr.Gate.Proof.Sub.KfSigkill.ConfigFdBack
import ProvableZdr.Gate.Proof.Machine.ForkHistoryFdsPid1
import ProvableZdr.Gate.Proof.Machine.Extra.RunResources
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Schedule
import ProvableZdr.Gate.Proof.NetworkPeer

/-! Transport of the live CONFIG session, including the original open description and
the connected remote endpoint, through serving-time machine decisions. -/

namespace ProvableZdr.Gate.Proof.KfSigkill.ConfigFd
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Sub.Kept ForkHistory

/-- An existing socket file still reports the same connected port on this edge. -/
def PeerKept (s u : KernelState) (ch : SessionFd) : Prop :=
  ∀ file : OpenFile, file.target = .socket ch.socket →
    installed.vsock.peer s file = some (3, 5000) →
    installed.vsock.peer u file = some (3, 5000)

private theorem peer_of_sockets {s u : KernelState} {ch : SessionFd}
    (same : u.external.sockets = s.external.sockets) : PeerKept s u ch := by
  intro f target seen
  rw [LinuxLemmas.peer_eq] at seen ⊢
  change (do
    let a ← u.external.socketForTarget? f.target
    let .connected remote _ ← a.vsockState? | none
    return (remote.cid.toNat, remote.port.toNat)) = _
  simpa only [target, KernelData.socketForTarget?, KernelData.socket?, same] using
    (show (do
      let a ← s.external.socketForTarget? f.target
      let .connected remote _ ← a.vsockState? | none
      return (remote.cid.toNat, remote.port.toNat)) = some (3, 5000) from seen)

/-- The post-state still has the original open file pointing at the session socket. -/
def SessionFile (u : KernelState) (ch : SessionFd) : Prop :=
  ∃ f, u.external.openFiles.openFiles.get? ch.ofd = some f ∧ f.target = .socket ch.socket

/-- A descriptor frame disjoint from the CONFIG fd carries the slot and the open file id.
The peer frame covers edits to the socket's protocol state. -/
theorem live_of_frame_with_file {S : Nat → Prop} {s u : KernelState} {ch : SessionFd}
    (frame : Pid1FdsEqExcept S s.external u.external) (outside : ¬ S ch.fd)
    (peer : SessionFile u ch → PeerKept s u ch) (old : ch.live installed s) : ch.live installed u := by
  obtain ⟨desc, f, found, sid, remote⟩ := old
  simp only [descriptorId, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at desc
  obtain ⟨t, tr, table, ft, ent, slot, id⟩ := desc
  obtain ⟨t', tr', ftId, _⟩ := frame.task t tr
  obtain ⟨table', ft', «slots», _⟩ := frame.table t table tr ft
  obtain ⟨g, gh, _, kept⟩ := frame.openForth t table ch.fd ent f outside tr ft slot (id ▸ found)
  have target : f.target = .socket ch.socket := by
    change (match f.target with | .socket i => some i | _ => none) = some ch.socket at sid
    cases h : f.target <;> simp_all
  have same := kept.eq (by rw [target]; exact ⟨by nofun, by nofun, by nofun⟩)
  refine ⟨?_, g, id ▸ gh, ?_, ?_⟩
  · simp only [descriptorId, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq]
    exact ⟨t', tr', table', ftId.symm ▸ ft', ent, («slots» _ outside).trans slot, id⟩
  · change (match g.target with | .socket i => some i | _ => none) = some ch.socket
    rw [same, target]
  · have seen := peer ⟨g, id ▸ gh, same.trans target⟩ f target remote
    rw [LinuxLemmas.peer_eq] at seen ⊢
    change (do
      let a ← u.external.socketForTarget? g.target
      let .connected remote _ ← a.vsockState? | none
      return (remote.cid.toNat, remote.port.toNat)) = _
    rw [same]
    exact seen

theorem live_of_frame {S : Nat → Prop} {s u : KernelState} {ch : SessionFd}
    (frame : Pid1FdsEqExcept S s.external u.external) (outside : ¬ S ch.fd)
    (peer : PeerKept s u ch) (old : ch.live installed s) : ch.live installed u :=
  live_of_frame_with_file frame outside (fun _ => peer) old

theorem live_run {h s u i es ch} (parts : Parts h s) (old : SessionFd.live ch installed s)
    (step : Engine.step P s (.run i) = .next u es) : ch.live installed u := by
  have resources := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.RunResources
    ProvableZdr.Gate.Proof.Extra.KernelStop.Resources.run) (KernelFrame.run_edits parts.machine step)
      (Extra.KernelStop.Resources.initial parts.stop parts.prefixData.noStarting)
  exact live_of_frame (S := fun _ => False)
    (.of_fdsEq (Pid1FdsEq.TablesOpenEq.run parts.machine step).toPid1FdsEq) id
    (peer_of_sockets resources.sockets) old

theorem live_schedule {s u tid es ch} (mi : MachineInv s) (old : SessionFd.live ch installed s)
    (step : Engine.step P s (.schedule tid) = .next u es) : ch.live installed u := by
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  have stored := (KernelFrame.schedule mi step).stored.fields
  have sockets := congrArg KernelData.sockets stored
  exact live_of_frame (S := fun _ => False)
    (.of_fdsEq (Pid1FdsEq.TablesOpenEq.schedule ready step).toPid1FdsEq) id
    (peer_of_sockets sockets) old

end ProvableZdr.Gate.Proof.KfSigkill.ConfigFd
