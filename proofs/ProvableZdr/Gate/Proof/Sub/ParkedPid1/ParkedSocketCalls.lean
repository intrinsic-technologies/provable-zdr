import ProvableZdr.Gate.Proof.Sub.ParkedPid1.ParkedSocketPresent

namespace ProvableZdr.Gate.Proof.Sub.ParkedPid1.ParkedSocket
open Spec Spec.Gate LinuxUser LinuxUserProofs KfSigkill.ConfigFd

/-- A live session observes an actual connected row before the child runs. -/
theorem live_peer {s : KernelState} {ch : SessionFd} (live : ch.live installed s) :
    ∃ peer, ReadParts.PeerAt s.external ch.socket peer := by
  obtain ⟨_,f,_,id,remote⟩ := live
  rw [LinuxLemmas.peer_eq] at remote
  change (do
    let a ← s.external.socketForTarget? f.target
    let .connected p _ ← a.vsockState? | none
    return (p.cid.toNat,p.port.toNat)) = some _ at remote
  simp only [target_of_live id, KernelData.socketForTarget?] at remote
  cases found : s.external.socket? ch.socket with
  | none => simp [found] at remote
  | some sock =>
    cases proto : sock.protocolState with
    | vsock state =>
      cases state with
      | connected peer q => exact ⟨peer,sock,q,found,proto⟩
      | _ => simp [found, Socket.vsockState?, proto] at remote

/-- Except for exec and group exit, every child call preserves the watched socket's existence. -/
theorem ordinary {h s w tid answers r u es} {ch : SessionFd} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (call : KernelData.PendingSyscall s.external tid) (child : tid ≠ pid1)
    (other : (Engine.syscallNumber call.entry.context).toNat ∉ [59,231])
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (completed : Engine.completeSyscall P s tid r = .next u es) (stored : KernelFrame.Stored r.kernel u.external)
    (live : ch.live installed s) : (u.external.socket? ch.socket).isSome = true := by
  have census : ∀ n ∈ childGateNumbers ++ Llama2c.allowedNumbers, n ∉ [59,231] →
      n ∈ SocketTableFrame.numbers ∨ n = 2 ∨ n = 34 ∨ n = 3 ∨ n = 33 ∨ n ∈ [0,1,19,20] := by decide +kernel
  obtain ⟨peer,prior⟩ := live_peer live
  have storage := congrArg KernelData.sockets stored.fields
  have completedSockets : u.external.sockets = r.kernel.sockets := storage
  have finish (same : r.kernel.sockets = s.external.sockets) : (u.external.socket? ch.socket).isSome = true := by
    obtain ⟨sock,_,found,_⟩ := prior
    simpa only [KernelData.socket?, completedSockets,same] using
      (Option.isSome_iff_exists.mpr ⟨sock,found⟩)
  rcases census _ (src.machine.childCalls.pending_number child call) other with raw | op | pause | close | dup | io
  · exact finish (SocketTableFrame.raw inv src.machine call raw ran)
  · exact finish (Files.open_dispatch_process_tables ((BitVec.eq_of_toNat_eq (y := 2#64) op) ▸ ran)).2.1
  · apply finish
    rw [(KernelFrame.pause_kernel call ((BitVec.eq_of_toNat_eq (y := 34#64) pause) ▸ ran)).1]
    rfl
  · exact close_dup inv src call child (.inl (BitVec.eq_of_toNat_eq close)) ran completed stored live
  · exact close_dup inv src call child (.inr (BitVec.eq_of_toNat_eq dup)) ran completed stored live
  · have after := (privconst% ProvableZdr.Gate.Proof.Sub.KfSigkill.ConfigFdPeerIO
        ProvableZdr.Gate.Proof.KfSigkill.ConfigFd.PeerIO.execute)
        ⟨⟨prior,Files.DeliveryReady.of_process src.machine.pid1.pid1Process src.machine.defaultActions,
          src.machine.sockets⟩,KernelFrame.callerTargets src.machine call⟩ io ran
    obtain ⟨sock,_,found,_⟩ := after
    simpa only [KernelData.socket?, completedSockets] using
      (Option.isSome_iff_exists.mpr ⟨sock,found⟩)

end ProvableZdr.Gate.Proof.Sub.ParkedPid1.ParkedSocket
