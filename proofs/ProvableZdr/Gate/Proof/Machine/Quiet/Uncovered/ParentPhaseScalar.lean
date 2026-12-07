import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentTransferSite
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentArmKey
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentScalarStores
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentAttestArms

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire.Scalar
open Spec Spec.Gate LinuxUser Pid1Entries Sub.Kept

def loadStores : List Nat := (scalarStorePCs.map BitVec.toNat).filter fun n => 0x402976 ≤ n && n ≤ 0x402a4f

/-- All phase callers except ATTEST have already consumed LOAD, including the READY arm. -/
theorem phase_caller {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) (sel : Control.selected s)
    (pc : s.RIP.toNat ∈ loadStores ++ seedStores) :
    [0x400020,0x400d48] <+: callSites h ∨ PastLoad h := by
  have table : (loadStores ++ seedStores).all (fun n => ReleasePC.reached n && fnOf n == 0x4011a0) = true :=
    by decide +kernel
  have ⟨reached,fn⟩ := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp table _ pc)
  have later {n : Nat} (chain : [0x400020,n] <+: callSites h) (done : afterLoadPC n = true) : PastLoad h :=
    past_load_under_main inv src (chain.subset (by simp)) done
  rcases Transfer.chain_of_phase inv src sel reached (eq_of_beq fn) with ⟨k,chain⟩ | chain
  · have callers : ∀ k : Fin 5, (Transfer.leg k).2.2 = 0x400d48 ∨ afterLoadPC (Transfer.leg k).2.2 = true :=
      by decide +kernel
    rcases callers k with ip | done
    · exact .inl (ip ▸ chain)
    · exact .inr (later chain done)
  · exact .inr (later chain (by decide))

/-- The LOAD erase runs after the monitor has released the scalar. ATTEST cannot reach this arm. -/
theorem load_wipe {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) (sel : Control.selected s)
    (pc : s.RIP.toNat ∈ loadStores) : PastLoad h := by
  rcases phase_caller inv src sel (List.mem_append_left _ pc) with chain | done
  · obtain ⟨_,test⟩ := List.mem_filter.mp pc
    have ⟨lo,hi⟩ := (Bool.and_eq_true _ _).mp test
    simp only [decide_eq_true_eq] at lo hi
    apply False.elim
    apply Attest.arms_row_never inv (parts_of_src src) (past_of_src src) (.inl (Control.activeContext sel.1 sel.2))
    exact ⟨⟨0x401dc5,0x402d1b,[0x400020,0x400d48]⟩,by decide,by change 0x401dc5 ≤ s.RIP.toNat; omega,
      by change s.RIP.toNat ≤ 0x402d1b; omega,chain⟩
  · exact done

end ProvableZdr.Gate.Proof.QuietRest.ParentWire.Scalar
