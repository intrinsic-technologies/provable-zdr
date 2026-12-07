import ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedSig.ConnectHistory
import ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedSig.ConnectChain
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.CarriedCalls.CallConnect

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Syscalls Boot Sub.Kept

theorem connectReady {h s w} (ledger : BootLedger h s) (inv : Invariant installed h s w) (src : SourceFacts h s)
    (call : KernelData.PendingSyscall s.external pid1)
    (nr : Engine.syscallNumber call.entry.context = 42) :
    VM.OnlyTask s pid1 ∧ ∃ fd id port, SockFd s fd id ∧ FreshSocket s.external id ∧
      (call.entry.context.get .rdi).toNat = fd ∧ (call.entry.context.get .rdx).toNat = 16 ∧
      SockaddrPart s (call.entry.context.get .rsi).toNat port 16 := by
  have st := ledger (pendingConnectBoot inv src call nr)
  refine ⟨st.only, ?_⟩
  obtain ⟨_, found, phase⟩ := pendingSyscall_lookup call
  obtain ⟨cm, ok, chain⟩ : ∃ cm, (cm = 0x400aa7 ∨ cm = 0x400ac9) ∧
      callers h = [0x400542, cm, 0x40000a] := by
    rcases pendingConnectChain src.machine st call nr with e | e
    · exact ⟨_, .inl rfl, e⟩
    · exact ⟨_, .inr rfl, e⟩
  have row := (st.rows.2 _ found).2.1 _ phase
  change bootRow h s (.inCall false) _ at row
  have wrapped : wrapperRow [0x400542,cm,0x40000a] (.inCall false) h s (Pid1Prov.savedIssueContext call.entry) := by
    simpa [bootRow, chain] using row
  have r := (wrapperRow_connect ok).mp wrapped
  obtain ⟨_,_,_,_,id,fd,pre,_⟩ := r
  have pc := pendingConnectPC src.machine call nr
  obtain ⟨rdi, addr, rdx, _, phases⟩ := pre (by omega)
  have fresh := (phases.resolve_right (fun q => Bool.noConfusion q.1)).2.2
  exact ⟨_,id,_,fd,fresh,rdi,rdx (by omega),addr rfl⟩

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
