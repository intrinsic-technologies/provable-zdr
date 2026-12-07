import ProvableZdr.Gate.Proof.Pid1Prov.TransferEdges
import ProvableZdr.Gate.Proof.Pid1Prov.RepEntry
import ProvableZdr.Gate.Proof.Pid1Prov.EncoderCopyInputs

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUser.Machine Census.Prov

/-- Selected REP iterations that leave RIP on their own instruction preserve its row. -/
def RepSelfTransfer (h : List Edge) (s : KernelState) : Prop :=
  ∀ {i u es}, Control.selected s → s.RIP.toNat ∈ repSelfPCs → u.RIP = s.RIP →
    HoldsAt gateTable h s (ThreadContext.capture s) →
    Engine.step P s (.run i) = .next u es →
    HoldsAt gateTable (h ++ [⟨s, .run i, u, es⟩]) u (ThreadContext.capture u)

/-- Dispatch all eleven self edges, given the two encoder memcpy invocations. -/
theorem repSelfTransfer_of_encoderInputs (encoder : EncoderCopyInputs) {h s w}
    (inv : Invariant installed h s w) (src : SourceFacts h s) : RepSelfTransfer h s := by
  intro i u es active site same table run
  simp only [repSelfPCs,List.mem_cons,List.not_mem_nil,or_false] at site
  rcases site with pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc
  · exact fixedRepStep .record inv active (BitVec.eq_of_toNat_eq pc) same run
  · exact fixedRepStep (.wipe .p256) inv active (BitVec.eq_of_toNat_eq pc) same run
  · exact fixedRepStep (.wipe .hkdf) inv active (BitVec.eq_of_toNat_eq pc) same run
  · exact fixedRepStep (.wipe .aes) inv active (BitVec.eq_of_toNat_eq pc) same run
  · exact fixedRepStep (.wipe .terminal) inv active (BitVec.eq_of_toNat_eq pc) same run
  · exact memsetSelfTransfer .align inv src active (BitVec.eq_of_toNat_eq pc) same table run
  · exact memsetSelfTransfer .words inv src active (BitVec.eq_of_toNat_eq pc) same table run
  · exact memsetSelfTransfer .tail inv src active (BitVec.eq_of_toNat_eq pc) same table run
  · exact memcpySelfTransfer .lead encoder inv src active (BitVec.eq_of_toNat_eq pc) same table run
  · exact memcpySelfTransfer .words encoder inv src active (BitVec.eq_of_toNat_eq pc) same table run
  · exact memcpySelfTransfer .tail encoder inv src active (BitVec.eq_of_toNat_eq pc) same table run

theorem repSelfTransfer_of_source {h s w} (inv : Invariant installed h s w)
    (src : SourceFacts h s) : RepSelfTransfer h s :=
  repSelfTransfer_of_encoderInputs encoderCopyInputs_of_source inv src

/-- The six incoming setup instructions for the shared memset and memcpy REP sites. -/
theorem sharedRepEntry_of_source {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (active : Control.selected s) (pair : (s.RIP.toNat,u.RIP.toNat) ∈ sharedRepEntryPairs)
    (run : Engine.step P s (.run i) = .next u es) :
    HoldsAt gateTable (h ++ [⟨s,.run i,u,es⟩]) u (ThreadContext.capture u) :=
  sharedRepEntry_of_encoderInputs encoderCopyInputs_of_source inv src active pair run

end ProvableZdr.Gate.Proof.Pid1Prov
