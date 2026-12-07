import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentChunkStores

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire.Chunk
open Spec Spec.Gate LinuxUser LinuxUserProofs Sub.Kept WriteCensus

private def indexRow : Row where
  anchors := []
  live := []
  bytes := [(0x5510d8,0x5510dc)]

private def storeOK (entry : BitVec 64 × WriteKind) : Bool :=
  writeOK indexRow entry.1.toNat entry.2 || entry.1 == 0x4000a7 ||
    entry.1 == 0x403216 || checkedPCs.contains entry.1.toNat

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem census : All.allEntries.all storeOK = true := by decide +kernel

/-- Every measured gate instruction except terminal scrub and the committed increment keeps
the four bytes of the chunk index. -/
theorem gate_keeps {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (gate : Control.GateInstruction s)
    (step : Engine.step P s (.run i) = .next u es) (scrub : s.RIP ≠ 0x4000a7)
    (inc : s.RIP ≠ 0x403216) (a : Nat) (addr : IndexByte a) :
    Control.gateByte u a = Control.gateByte s a := by
  by_cases known : s.RIP.toNat ∈ checkedPCs
  · exact checked_stores _ known inv src sel rfl step a addr
  apply own_bytes_of_ok (r := indexRow) inv (parts_of_src src) (past_of_src src) sel
    (Census.gate_reached_of_gateInstruction gate) _ step a ⟨_,List.mem_cons_self,addr⟩
  intro wk row
  have ok := List.all_eq_true.mp census _ row
  simpa only [storeOK,Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem, scrub,inc,known,or_false] using ok

end ProvableZdr.Gate.Proof.QuietRest.ParentWire.Chunk
