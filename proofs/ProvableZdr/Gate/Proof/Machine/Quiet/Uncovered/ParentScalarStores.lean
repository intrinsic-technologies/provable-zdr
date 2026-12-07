import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentReadEntry
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentRbxInterval

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire.Scalar
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86Proofs CallSetup Census WriteCensus
open Sub.Kept
open Sub.Kept.PhaseSrc (ctxOf here_of)

def InScalar (a : Nat) : Prop := 0x451040 ≤ a ∧ a < 0x451060

abbrev rbxClear := rbxClearIn 0x451040 0x451060

theorem rbxClear_keepsS {pc : Nat} (ok : rbxClear pc = true) : LibStores.StoreKeepsQS InScalar pc :=
  rbxClearIn_keeps ok

def seedStores : List Nat := [0x402d4b,0x402d52,0x402d61,0x402d70]
def sessionStores : List Nat := SlotLoose.rbxStorePCs.filter fun n =>
  !seedStores.contains n && !(0x402976 ≤ n && n ≤ 0x402a4f)

set_option maxRecDepth 65536 in
private theorem session_clear : sessionStores.all rbxClear = true := by decide +kernel

def checkedPCs : List Nat := sessionStores ++ PhaseLoops.phaseLoopPCs ++ SlotLoose.wipeStorePCs ++
  LibStores.repStorePCs ++ [0x40042e,0x400487]

theorem stores : ∀ pc ∈ checkedPCs, LibStores.StoreKeepsQS InScalar pc := by
  intro pc mem
  simp only [checkedPCs,List.mem_append,List.mem_cons,List.mem_nil_iff,or_false] at mem
  rcases mem with (((s | p) | w) | l) | (rfl | rfl)
  · exact rbxClear_keepsS (List.all_eq_true.mp session_clear _ s)
  · intro h s w i u es inv src sel ip run a q
    rcases PhaseLoops.phaseLoopPCs_split pc p with d | z | rfl
    · exact PhaseLoops.Decrypt.decrypt_withinS pc d inv src sel ip run a (.inl (by unfold InScalar at q; omega))
    · exact PhaseLoops.Zero.zero_withinS pc z inv src sel ip run a (.inr q.1)
    · exact PhaseLoops.Pipe.pipe_withinS inv src sel ip run a (.inl (by unfold InScalar at q; omega))
  · intro h s v i u es inv src sel ip run a q
    exact SlotLoose.wipe_stores_frame pc w inv (Pid1Entries.Wipe.postInvS inv src) sel ip run a
      (.inl (by unfold InScalar at q; omega))
  · intro h s v i u es inv src sel ip run a q
    exact LibStores.rep_keepsS pc l inv src sel ip run a
      (by unfold LibStores.RepClear InScalar at *; omega)
  · intro h s w i u es inv src sel ip run a q
    have rb := LibStores.rbp_body_src inv src sel (by omega) (by omega)
    refine (W400400.write40042e inv sel (BitVec.eq_of_toNat_eq ip) run).1 a ?_
    rintro ⟨j,jlt,rfl⟩
    have base : gpr64 s 5 = 0x451080 := rb
    have addr : ((0x451080 : BitVec 64) + 0x18 + BitVec.ofNat 64 j).toNat = 0x451098+j := by
      rw [BitVec.toNat_add,BitVec.toNat_ofNat]
      have e : ((0x451080 : BitVec 64) + 0x18).toNat = 0x451098 := by decide
      rw [e]; omega
    unfold InScalar at q
    rw [base,addr] at q
    omega
  · intro h s v i u es inv src sel ip run a q
    exact LibStores.cleanup_400487S inv src sel ip run a (.inl (by unfold InScalar at q; omega))

/-- Pointwise preservation of the scalar transfers the old attestation across this run. -/
theorem wire_of_keeps {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (hist : h ≠ []) (quiet : NoEmission h s (.run i) u es) (on : Control.selected u)
    (outside : outsideWire u.RIP.toNat)
    (keep : ∀ a, InScalar a → Control.gateByte u a = Control.gateByte s a) :
    WireRefinement installed (h ++ [⟨s,.run i,u,es⟩]) u w := by
  obtain ⟨b,size,old⟩ := scalar_bytes inv src
  have fixed (j) (lt : j < b.size) := keep (0x451040+j) (by unfold InScalar; omega)
  have pos : 0 < b.size := by omega
  have anchor : (Control.gateByte u (0x451040+0)).isSome := by
    rw [fixed 0 pos,Contracts.Wire.gateByte_of_bytesAt old ⟨0,pos⟩]; rfl
  have now := ReadParts.bytesAt_keep old ⟨_,anchor⟩ fixed
  apply wire_selected_away inv hist quiet on outside
  simpa only [bytesAt,size] using now.trans old.symm

end ProvableZdr.Gate.Proof.QuietRest.ParentWire.Scalar
