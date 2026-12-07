import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentSendSpan
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentServingFd

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup Sub.Kept KfSigkill KfSigkill.ConfigFd

private theorem no_setup_on_send {h s tid} (mi : MachineInv s) (on : OnSendRow h s)
    (call : KernelData.PendingSyscall s.external tid) :
    (Engine.syscallNumber call.entry.context).toNat ∉ [41, 42] := by
  intro setup
  by_cases parent : tid = pid1
  · subst tid
    obtain ⟨_, found, phase⟩ := pendingSyscall_lookup call
    have member := SessionRbxParts.saved_row mi found (.inl phase)
    have outside : ∀ z ∈ Coverage.syscallRows, z.2 ∈ [41,42] → ReleasePC.reached z.1 = true ∧
        ∀ p ∈ sessionRow.live ++ sessionRow.anchors, ¬ (p.lo ≤ z.1 ∧ z.1 ≤ p.hi) := by decide +kernel
    obtain ⟨measured, apart⟩ := outside _ member setup
    obtain ⟨p, live, lo, hi, _⟩ := on _ (.inr ⟨_, _, found, .inl phase, rfl⟩) measured
    exact apart p live ⟨lo, hi⟩
  · have disjoint : ∀ n ∈ childGateNumbers ++ Llama2c.allowedNumbers, n ∉ [41,42] := by decide +kernel
    exact disjoint _ (mi.childCalls.pending_number parent call) setup

private theorem reply_peer {h s w u answers es} (inv : Invariant installed h s w) (src : ReadSrc h s)
    (on : OnSendRow h s) (step : Engine.step P s (.reply answers) = .next u es) :
    ConnectedSurvivors s.external u.external := by
  cases KernelFrame.reply src.parts.machine step with
  | syscall call r pending ran _ allowed _ _ _ _ _ _ _ _ _ _ _ stored _ _ _ _ =>
    have sockets := congrArg KernelData.sockets stored.fields
    apply ConnectedSurvivors.finish (m := r.kernel) _ sockets
    rcases (privconst% ProvableZdr.Gate.Proof.Sub.KfSigkill.ConfigFdPeerReply
      ProvableZdr.Gate.Proof.KfSigkill.ConfigFd.split_numbers) _ allowed with fd | fixed | setup | group | rest
    · exact connected_fd_call src.parts.machine call fd ran
    · exact connected_of_sockets (SocketTableFrame.raw inv src.parts.machine call fixed ran)
    · exact (no_setup_on_send src.parts.machine on call setup).elim
    · exact connected_of_survivors (SocketExit.dispatch src.parts.machine call
        (BitVec.eq_of_toNat_eq (y := 231#64) group) ran)
    · have groups : ∀ n ∈ remainingPeerCalls, n ∈ [0,1,19,20] ∨ n = 59 := by decide +kernel
      rcases groups _ rest with io | exec
      · exact PeerIO.dispatch src.parts.machine call io ran
      · exact SocketExec.dispatch src.parts.machine call (BitVec.eq_of_toNat_eq (y := 59#64) exec) ran
  | exit r current found phase ran _ _ release notify stored _ _ _ =>
    apply connected_exit src _ release notify
    intro stage
    obtain ⟨_, _, _, _, body⟩ := Extra.KernelStop.cleanup_outcome (answers := answers)
      inv src.parts.stop src.parts.machine current found phase stage
    have sockets := congrArg KernelData.sockets stored.fields
    simp only [Syscalls.runOutcome, body] at ran
    cases answers <;> cases ran
    exact sockets
  | start _ found phase _ _ _ _ _ _ _ _ _ _ => exact (src.parts.prefixData.noStarting _ _ _ _ found phase).elim


theorem send_peer {h s w d u es} (inv : Invariant installed h s w) (source : SourceFacts h s)
    (on : OnSendRow h s) (step : Engine.step P s d = .next u es)
    (kind : (∃ a, d = .reply a) ∨ ∃ t a, d = .resume t a) : ConnectedSurvivors s.external u.external := by
  rcases kind with ⟨_,rfl⟩ | ⟨_,_,rfl⟩
  · exact reply_peer inv ⟨parts_of_src source,source.extra.transfers,source.extra.session⟩ on step
  · exact connected_resume source.machine waitPeerRows step

end ProvableZdr.Gate.Proof.QuietRest.ParentWire
