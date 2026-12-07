import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentSeedScalar
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentCleanupScalar
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentScrub

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire.Scalar
open Spec Spec.Gate LinuxUser

private def covered (pc : Nat) : Bool :=
  checkedPCs.contains pc || scrubPCs.contains pc || cleanupScalar pc || afterLoadPC pc ||
    decide (0x402976 ≤ pc ∧ pc ≤ 0x402a4f) || seedStores.contains pc

private abbrev scalarBounds := privconst% ProvableZdr.Gate.Proof.Machine.Quiet.RestGateWire
  ProvableZdr.Gate.Proof.QuietRest.scalarRow

private def checkedRow (r : BitVec 64 × WriteCensus.WriteKind) : Bool :=
  Sub.Kept.writeOK scalarBounds r.1.toNat r.2 || covered r.1.toNat

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem classified : WriteCensus.All.allEntries.all checkedRow = true := by
  rw [WriteCensus.All.allEntries,List.all_flatten]
  simp only [WriteCensus.All.allRegions,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel

set_option maxRecDepth 65536 in
/-- All measured stores that can overlap the scalar either preserve its bytes or run when the
successor does not require them. -/
theorem wire {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (hist : h ≠ []) (sel : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (quiet : NoEmission h s (.run i) u es) (on : Control.selected u) (outside : outsideWire u.RIP.toNat)
    (pc : s.RIP ∈ scalarStorePCs) : WireRefinement installed (h ++ [⟨s,.run i,u,es⟩]) u w := by
  obtain ⟨⟨n,k⟩,mem,same⟩ := List.mem_map.mp pc
  change n = s.RIP at same
  obtain rfl := same
  obtain ⟨entry,miss⟩ := List.mem_filter.mp mem
  change (!Sub.Kept.writeOK scalarBounds s.RIP.toNat k) = true at miss
  have actual := List.all_eq_true.mp classified _ entry
  have cases_ : covered s.RIP.toNat = true := by
    change (Sub.Kept.writeOK scalarBounds s.RIP.toNat k || covered s.RIP.toNat) = true at actual
    rcases (Bool.or_eq_true _ _).mp actual with clear | hit
    · exact Bool.noConfusion ((congrArg Bool.not clear).symm.trans miss)
    · exact hit
  simp only [covered,Bool.or_eq_true,List.contains_eq_mem,decide_eq_true_eq] at cases_
  rcases cases_ with ((((fixed | scrub) | cleanup) | main) | wipe) | seed
  · exact wire_of_keeps inv src hist quiet on outside (stores _ fixed inv src sel rfl step)
  · apply wire_of_keeps inv src hist quiet on outside
    intro a q
    exact scrub_bytes inv src sel step scrub a (.inl ⟨q.1, by unfold InScalar at q; omega⟩)
  · exact cleanup_scalar_wire inv src sel on outside cleanup
  · exact wire_inactive on outside ((past_load_at_main inv src sel main).inactive _ u)
  · exact wire_inactive on outside ((load_wipe inv src sel (List.mem_filter.mpr
      ⟨List.mem_map_of_mem pc, by simp [wipe.1,wipe.2]⟩)).inactive _ u)
  · exact seed_wire inv src sel quiet on outside seed

end ProvableZdr.Gate.Proof.QuietRest.ParentWire.Scalar
