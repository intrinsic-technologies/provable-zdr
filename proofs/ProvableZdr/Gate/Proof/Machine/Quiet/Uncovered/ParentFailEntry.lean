import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentArmKey

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire
open Spec Spec.Gate LinuxUser LinuxUserPrelude CallSetup Census Pid1Entries

/-- A gate_main cut that is neither a read return nor a CALL continuation has only
the ordinary predecessors in the measured census. -/
theorem gate_sources (sources targets : List Nat)
    (sweep : All.allEntries.all (intoOk sources targets) = true)
    (calls : All.allEntries.all (callOk targets) = true)
    (bounds : ∀ n ∈ targets, ReleasePC.reached n = true ∧ n < 0x4011a0)
    (off : 0x400b7e ∉ targets ∧ 0x400cf0 ∉ targets)
    {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (run : Engine.step P s (.run i) = .next u es)
    (on : Control.selected u) (target : u.RIP.toNat ∈ targets) : s.RIP.toNat ∈ sources := by
  rcases into_genS sources targets sweep calls bounds inv src sel run on target with
    hit | ⟨f,tail,head,rd,dest⟩
  · exact hit
  rcases readCall_continuation (head ▸ List.mem_cons_self) rd with ⟨_,pc⟩ | ⟨_,pc⟩
  · rw [dest,pc] at target; exact (off.1 target).elim
  · rw [dest,pc] at target; exact (off.2 target).elim

set_option maxRecDepth 65536 in
/-- Every instruction entering either FAIL header keeps the successor wire refinement. -/
theorem fail_entry {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (hist : h ≠ []) (sel : Control.selected s) (run : Engine.step P s (.run i) = .next u es)
    (quiet : NoEmission h s (.run i) u es) (on : Control.selected u) (pc : u.RIP.toNat ∈ ReleasePC.failHeaders) :
    WireRefinement installed (h ++ [⟨s,.run i,u,es⟩]) u w := by
  by_cases recov : u.RIP = 0x40105c
  · have fromPC := gate_sources (readRejects ++ [0x40100a,0x40102b,0x40105a]) [0x40105c]
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
      inv src sel run on (by rw [recov]; decide)
    rcases List.mem_append.mp fromPC with hit | hit
    · exact read_reject inv src hist sel run quiet on hit recov
    · apply arm_reject inv src sel on _ pc
      exact (show ∀ p ∈ [0x40100a,0x40102b,0x40105a], afterLoadPC p = true by decide) _ hit
  · have target : u.RIP.toNat ∈ [0x40114b] := by
      simp only [ReleasePC.failHeaders,List.mem_cons,List.not_mem_nil,or_false] at pc ⊢
      rcases pc with v | v
      · exact (recov (BitVec.eq_of_toNat_eq v)).elim
      · exact v
    have fromPC := gate_sources [0x400e1d,0x400fd6,0x400fed] [0x40114b]
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
      inv src sel run on target
    apply arm_reject inv src sel on _ pc
    exact (show ∀ p ∈ [0x400e1d,0x400fd6,0x400fed], afterLoadPC p = true by decide) _ fromPC

end ProvableZdr.Gate.Proof.QuietRest.ParentWire
