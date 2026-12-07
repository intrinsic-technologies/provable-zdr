import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentChunkBody
import ProvableZdr.Gate.Proof.Pid1Prov.OutputSpill
import ProvableZdr.Gate.Proof.Sub.Kept.SessionErrCore

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire.Chunk
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86Proofs CallSetup Census WriteCensus
open Sub.Kept Sub.Kept.SlotLoops

private def sessionStores := SlotLoose.rbxStorePCs.erase 0x403216

set_option maxRecDepth 100000 in
private theorem session_clear : sessionStores.all (rbxClearIn 0x5510d8 0x5510dc) = true := by decide +kernel

private theorem main_frame (pc : Nat) (m : pc ∈ SlotLoose.mainLoopPCs) :
    LibStores.StoreKeepsQS IndexByte pc := by
  have cases : ∀ p ∈ SlotLoose.mainLoopPCs, p ∈ scrubPCs 0x400dca ∨ p ∈ scrubPCs 0x400edf ∨
      p ∈ scrubPCs 0x40100c ∨ p ∈ scrubPCs 0x4010ef ∨ p ∈ constPCs ∨ p = 0x400699 := by decide +kernel
  have saved : PhaseR14SlotSrc := SaveCalls.phaseR14Slot_src Pid1Prov.outputSpill
  rcases cases pc m with p | p | p | p | p | rfl
  · exact @body_stores_frame _ _ _ (scrub_400dcaS saved) pc p
  · exact @body_stores_frame _ _ _ (scrub_400edfS saved) pc p
  · exact @body_stores_frame _ _ _ (scrub_40100cS saved) pc p
  · exact @body_stores_frame _ _ _ (scrub_4010efS saved) pc p
  · intro h s w i u es inv src sel ip step a addr
    exact const_stores_frame pc p inv (Pid1Entries.Scrub.inv_ofS (scrubLength_src saved) inv src)
      sel ip step a (by unfold IndexByte at addr; omega)
  · intro h s w i u es inv src sel ip step
    obtain ⟨k, lt, eq⟩ := Pipe.s_word_at_src inv src sel (.inr ip)
    apply below W4005f0.write400699 inv sel (BitVec.eq_of_toNat_eq ip) step
    change (s.regValue .rax).toNat + 0 + 4 ≤ 0x5510d8
    omega

def checkedPCs := sessionStores ++ PhaseLoops.phaseLoopPCs ++ SlotLoose.wipeStorePCs ++
  LibStores.repStorePCs ++ SlotLoose.mainLoopPCs ++ [0x40042e,0x400487,0x4039a1]

theorem checked_stores (pc : Nat) (mem : pc ∈ checkedPCs) : LibStores.StoreKeepsQS IndexByte pc := by
  simp only [checkedPCs,List.mem_append,List.mem_cons,List.mem_nil_iff,or_false] at mem
  rcases mem with ((((s | p) | w) | l) | m) | rfl | rfl | rfl
  · exact rbxClearIn_keeps (List.all_eq_true.mp session_clear _ s)
  · intro h s w i u es inv src sel ip run a q
    rcases PhaseLoops.phaseLoopPCs_split pc p with d | z | rfl
    · exact PhaseLoops.Decrypt.decrypt_withinS pc d inv src sel ip run a (.inr (by unfold IndexByte at q; omega))
    · exact PhaseLoops.Zero.zero_withinS pc z inv src sel ip run a (.inr (by unfold IndexByte at q; omega))
    · exact PhaseLoops.Pipe.pipe_withinS inv src sel ip run a (.inr (by unfold IndexByte at q; omega))
  · exact @wipe_stores_frame pc w
  · intro h s w i u es inv src sel ip run a q
    exact LibStores.rep_keepsS pc l inv src sel ip run a (by unfold LibStores.RepClear IndexByte at *; omega)
  · exact @main_frame pc m
  · intro h s w i u es inv src sel ip step
    have rb : gpr64 s 5 = 0x451080 := LibStores.rbp_body_src inv src sel (by omega) (by omega)
    apply below W400400.write40042e inv sel (BitVec.eq_of_toNat_eq ip) step
    rw [rb]; decide
  · intro h s w i u es inv src sel ip step a q
    exact LibStores.cleanup_400487S inv src sel ip step a (.inr (by unfold IndexByte at q; omega))
  · intro h s w i u es inv src sel ip step
    have rb : gpr64 s 3 = 0x44e040 :=
      Session.rbx_err_src inv src (PhaseSrc.here_of sel)
        ⟨⟨0x40398d,0x4039a1,[]⟩,by decide,by show 0x40398d ≤ s.RIP.toNat; omega,
          by show s.RIP.toNat ≤ 0x4039a1; omega,List.nil_prefix⟩
    apply below W4011a0P10.write4039a1 inv sel (BitVec.eq_of_toNat_eq ip) step
    rw [rb]; decide

end ProvableZdr.Gate.Proof.QuietRest.ParentWire.Chunk
