import ProvableZdr.Gate.Proof.Sub.ParkedPid1.ParkedSocketRelease

namespace ProvableZdr.Gate.Proof.Sub.ParkedPid1.ParkedSocket
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls KfSigkill.ConfigFd

/-- Before release, the transfer, signal-only, and interrupt paths keep an existing
connected endpoint even when the wait concerns some other socket. -/
theorem waitBody {tid t entry w op c mid out sid peer} (gate : GateWait w)
    (chosen : Resume.ChosenBody tid t entry w op) (ready : Files.DeliveryReady c.kernel)
    (only : OnlyVsockSockets c.kernel) (prior : ReadParts.PeerAt c.kernel sid peer)
    (ran : op.run c = .ok (out,mid)) : ReadParts.PeerAt mid.kernel sid peer := by
  have unchanged (same : mid.kernel.sockets = c.kernel.sockets) : ReadParts.PeerAt mid.kernel sid peer := by
    simpa only [ReadParts.PeerAt,KernelData.socket?,same] using prior
  have io {op : SysM Outcome} (keep : ∀ id remote, PeerIO.Action id remote op)
      (run : op.run c = .ok (out,mid)) : ReadParts.PeerAt mid.kernel sid peer :=
    (keep sid peer ⟨prior,ready,only⟩ run).1
  cases w <;> try exact False.elim gate
  case pause =>
    cases chosen <;> rename_i eq <;> cases eq <;> cases ran <;> exact unchanged rfl
  case sleep =>
    obtain ⟨_, _, frame⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.ProcessResume
      ProvableZdr.Gate.Proof.Procs.sleep_body) chosen ran
    have sockets {k u : KernelData} (f : Procs.MemoryFrame k u) : u.sockets = k.sockets := by cases f; rfl
    exact unchanged (sockets frame)
  case child =>
    cases chosen with
    | signal eq => cases eq
    | interrupt eq => cases eq; cases ran; exact unchanged rfl
    | retry eq =>
      cases eq
      apply unchanged
      exact (privconst% ProvableZdr.Gate.Proof.Sub.KfSigkill.ConfigFdSocketCalls
        ProvableZdr.Gate.Proof.KfSigkill.ConfigFd.SocketTableFrame.waitScan) _ _ _ false rfl ran
  case pipeRead | pipeReadv =>
    cases chosen with
    | signal eq => cases eq
    | interrupt eq =>
      cases eq
      apply io _ ran
      intro id peer
      unfold Pipe.interruptRead
      repeat' first | with_reducible apply PeerIO.getPipe | with_reducible apply PeerIO.pipeOf | peer_io_walk
    | retry eq => cases eq; exact io (fun _ _ => PeerIO.pipeRead _ _ _) ran
  case pipeWrite | pipeWritev =>
    cases chosen with
    | signal eq => cases eq
    | interrupt eq =>
      cases eq
      apply io _ ran
      intro id peer
      unfold Pipe.interruptWrite
      repeat' first | with_reducible apply PeerIO.getPipe | with_reducible apply PeerIO.pipeOf
                    | with_reducible apply PeerIO.notifyWrite | peer_io_walk
    | retry eq => cases eq; exact io (fun _ _ => PeerIO.pipeWrite _ _ _ _) ran
  case socket sw =>
    cases sw <;> try exact False.elim gate
    rename_i wait
    cases wait <;> cases chosen <;> rename_i eq <;> cases eq <;> first
      | exact ((privconst% ProvableZdr.Gate.Proof.Sub.KfSigkill.ConfigFdPeerConnect
          ProvableZdr.Gate.Proof.KfSigkill.ConfigFd.PeerConnect.connectRow) _ _ ⟨ready,prior⟩ ran).2
      | exact ((privconst% ProvableZdr.Gate.Proof.Sub.KfSigkill.ConfigFdVsock
          ProvableZdr.Gate.Proof.KfSigkill.ConfigFd.VsockTransfer.resumeRow) _ _ _ ⟨ready,prior⟩ ran).2


theorem waitHandled {tid t e w body} {c mid : Context} {out} (gate : GateWait w)
    (pick : Resume.ChosenBody tid t e w body) (ready : Files.DeliveryReady c.kernel)
    (ran : body.run c = .ok (out,mid)) : Handled c.kernel mid.kernel := by
  have ops := (privconst% ProvableZdr.Gate.Proof.Machine.ChildResume ProvableZdr.Gate.Proof.Resume.operationsReady)
    ready tid t e gate
  suffices picked : Walk.Ends c.kernel body from (picked (.refl _) ran).1
  cases pick with
  | interrupt eq => exact (ops.1 _ eq).1
  | retry eq | signal eq =>
    rcases ops.2 with ⟨b,shape,walk,license⟩ | ⟨b,shape,walk,license⟩ <;>
      cases eq.symm.trans shape <;> exact walk

end ProvableZdr.Gate.Proof.Sub.ParkedPid1.ParkedSocket
