import ProvableZdr.Gate.Proof.Sub.ParkedPid1.PeerWireFrames
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ConfigFdPeerReply
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ConfigFdPeerWaits
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ConfigFdPeerIO
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ConfigFdSocketExec
import ProvableZdr.Gate.Proof.Sub.Kept.OfSrc

namespace ProvableZdr.Gate.Proof.Sub.ParkedPid1
open Spec Spec.Gate LinuxUser LinuxUserProofs KfSigkill.ConfigFd

/-- A child cannot issue a fresh socket or connect call. Its remaining native rows either
preserve the socket table, release file references, or transfer through an existing file. -/
theorem parked_child_call_peers {h s w tid answers r} (inv : Invariant installed h s w)
    (mi : MachineInv s) (call : KernelData.PendingSyscall s.external tid) (child : tid ≠ pid1)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    ConnectedSurvivors s.external r.kernel := by
  have census : ∀ n ∈ childGateNumbers ++ Llama2c.allowedNumbers,
      n ∈ framedSocketCalls ∨ n ∈ SocketTableFrame.numbers ∨ n ∈ [0,1,19,20] ∨
      n = 59 ∨ n = 231 := by decide +kernel
  rcases census _ (mi.childCalls.pending_number child call) with fd | same | io | exec | exit
  · exact connected_fd_call mi call fd ran
  · exact connected_of_sockets (SocketTableFrame.raw inv mi call same ran)
  · exact PeerIO.dispatch mi call io ran
  · exact SocketExec.dispatch mi call (BitVec.eq_of_toNat_eq (y := 59#64) exec) ran
  · exact connected_of_survivors (SocketExit.dispatch mi call (BitVec.eq_of_toNat_eq (y := 231#64) exit) ran)

/-- Completion preserves the socket table; exit cleanup, release and notification use their
own kernel frames. A visible PID 1 cannot be the pending caller. -/
theorem parked_reply_connected {h s w u answers es ctx} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (step : Engine.step P s (.reply answers) = .next u es)
    (shown : Control.scrubContext s = some ctx) : ConnectedSurvivors s.external u.external := by
  cases KernelFrame.reply src.machine step with
  | @syscall tid call r _ ran _ _ _ _ _ _ _ _ _ _ _ _ _ stored _ _ _ _ =>
    have child : tid ≠ pid1 := by
      rintro rfl
      obtain ⟨_,found,phase⟩ := pendingSyscall_lookup call
      simp [Control.scrubContext,found,phase] at shown
    have sockets := congrArg KernelData.sockets stored.fields
    exact (parked_child_call_peers inv src.machine call child ran).finish sockets
  | exit r current found phase ran _ _ released notified stored _ _ _ =>
    let source : KfSigkill.ReadSrc h s := ⟨Kept.parts_of_src src, src.extra.transfers, src.extra.session⟩
    apply connected_exit source _ released notified
    intro stage
    obtain ⟨_, _, _, _, body⟩ := Extra.KernelStop.cleanup_outcome (answers := answers)
      inv src.extra.stop src.machine current found phase stage
    have same := congrArg KernelData.sockets stored.fields
    simp only [Syscalls.runOutcome, body] at ran
    cases answers <;> cases ran
    exact same
  | start _ found phase => exact (src.extra.prefixRest.noStarting _ _ _ _ found phase).elim

/-- The remaining existence question concerns the particular connected file referenced by
PID 1's descriptor before the edge. Unrelated sockets may disappear during release. -/
def ParkedSocketPresent : Prop :=
  ∀ {h s w d u es ctx}, Invariant installed h s w → SourceFacts h s →
    ((∃ a, d = .reply a) ∨ ∃ t a, d = .resume t a) →
    Engine.step P s d = .next u es → Control.scrubContext s = some ctx → ParkedWith u ctx →
    ∀ ch : SessionFd, ch.live installed s → (u.external.socket? ch.socket).isSome = true

theorem parkedSessionPeer_of_present (present : ParkedSocketPresent) : ParkedSessionPeer := by
  intro h s w d u es ctx inv src which step shown held ch live f target
  have exists_ := present inv src which step shown held ch live
  have rows : ConnectedSurvivors s.external u.external := by
    rcases which with ⟨answers,rfl⟩ | ⟨tid,answers,rfl⟩
    · exact parked_reply_connected inv src step shown
    · exact connected_resume src.machine waitPeerRows step
  obtain ⟨_,old,_,sid,before⟩ := live
  have tag : old.target = .socket ch.socket := by
    change (match old.target with | .socket i => some i | _ => none) = some ch.socket at sid
    cases row : old.target <;> simp_all
  let remote (k : KernelData) (t : OpenTarget) := do
    let a ← k.socketForTarget? t
    let .connected p _ ← a.vsockState? | none
    return (p.cid.toNat, p.port.toNat)
  rw [LinuxLemmas.peer_eq] at before ⊢
  change remote s.external old.target = some (3,5000) at before
  change remote u.external f.target = some (3,5000)
  rw [tag] at before
  rw [target]
  cases lookup : s.external.socket? ch.socket with
  | none => simp [remote, KernelData.socketForTarget?, lookup] at before
  | some sock =>
    cases proto : sock.protocolState with
    | vsock vs =>
      cases vs with
      | connected p q =>
        obtain ⟨_,_,after,connected⟩ := rows ch.socket p ⟨sock,q,lookup,proto⟩ exists_
        simpa [remote, KernelData.socketForTarget?, after, Socket.vsockState?, connected] using
          (show p.cid.toNat = 3 ∧ p.port.toNat = 5000 by
            simpa [remote, KernelData.socketForTarget?, lookup, Socket.vsockState?, proto] using before)
      | _ => simp [remote, KernelData.socketForTarget?, lookup, Socket.vsockState?, proto] at before

end ProvableZdr.Gate.Proof.Sub.ParkedPid1
