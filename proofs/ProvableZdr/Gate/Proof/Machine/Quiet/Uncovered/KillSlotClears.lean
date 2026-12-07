import ProvableZdr.Gate.Proof.Sub.ChildReadEnds.ForkSlotStore
import ProvableZdr.Gate.Proof.Sub.Kept.SessionErrCore
import ProvableZdr.Gate.Proof.Sub.Kept.CleanupCore
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.Back
import ProvableZdr.Gate.Census.Rows.F400400
import ProvableZdr.Gate.Census.Rows.F4005f0
import ProvableZdr.Gate.Census.Rows.F400980P0
import ProvableZdr.Gate.Census.Rows.F4011a0P10

namespace ProvableZdr.Gate.Proof.QuietRest.ParentKill
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs X86Proofs
open CallSetup Census Census.Prov Sub.Kept

def SlotZero (s : KernelState) : Prop := ∀ j < 8, Control.gateByte s (0x451098 + j) = some 0

private def collectBase : Row where
  anchors := [Span.at 0x4037bc]
  live := [⟨0x4037c3,0x403874,[]⟩,
    ⟨0x400220,0x400234,[0x4037d9]⟩, ⟨0x400220,0x400234,[0x4037fd]⟩,
    ⟨0x400220,0x400234,[0x403821]⟩, ⟨0x400330,0x40034b,[0x403849]⟩,
    ⟨0x400280,0x400297,[0x403860]⟩]
  regs := [.rbx]

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

private theorem baseClosed : collectBase.closed = true := by kept_closed collectBase

private theorem collect_rbx {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (ip : s.RIP.toNat = 0x403874) : s.regValue .rbx = 0x44e040 := by
  obtain ⟨pre,e,_,post,i,split,prior,dec,on,anchor,regs,_⟩ := collectBase.holds_regs_src baseClosed
    (by simp [collectBase]) rfl (by simp [collectBase]) inv src _ (here_capture sel)
      ⟨⟨0x4037c3,0x403874,[]⟩,by decide,by change _ ≤ s.RIP.toNat; rw [ip]; decide,
        by change s.RIP.toNat ≤ _; rw [ip]; decide,List.nil_prefix⟩
  have atStore : e.before.RIP.toNat = 0x4037bc := by
    rcases anchor with ⟨_,p,mem,lo,hi,_⟩ | ⟨_,empty,_⟩
    · cases List.mem_singleton.mp mem; exact Nat.le_antisymm hi lo
    · cases empty
  have retained : e.after.regValue .rbx = e.before.regValue .rbx :=
    own_regs (r := collectBase) (pc := 0x4037bc) (by decide +kernel) prior on atStore
      (PhaseSrc.anchor_step inv split dec) .rbx (by decide)
  exact (regs .rbx (by decide)).trans (retained.trans (Sub.ChildReadEnds.ForkSlot.base_at_store
    prior (src_prefix src split) on (BitVec.eq_of_toNat_eq atStore)))

def clearPCs : List (BitVec 64) := [0x40042e,0x400628,0x400b4b,0x403874,0x4039a1]

/-- Boot initialization and the four cleanup paths each store zero to the whole child slot. -/
theorem clear_slot {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (after : Control.MachineControl (h ++ [⟨s,.run i,u,es⟩]) u)
    (sel : Control.selected s) (pc : s.RIP ∈ clearPCs) (step : Engine.step P s (.run i) = .next u es) :
    SlotZero u := by
  suffices write : Control.selected u ∧ memLoad u.external 0x451098 64 = 0 by
    intro j hj
    have zero : ∀ k : Fin 8, storedByte (0 : BitVec 64) k.val = 0 := by decide
    rw [← zero ⟨j,hj⟩]
    exact Receive.weights_bss_word_byte after write.1 0x451098 0 write.2 j hj
      (by change 0x408000 ≤ 0x451098 + j; omega) (by change 0x451098 + j < 0x554728; omega)
  simp only [clearPCs,List.mem_cons,List.not_mem_nil,or_false] at pc
  rcases pc with ip | ip | ip | ip | ip
  · obtain ⟨row,_⟩ := F400400.step40042e inv sel ip step
    refine ⟨⟨row.current.trans sel.1,row.task ▸ sel.2⟩,?_⟩
    have word : memLoad u.external (s.regValue .rbp + 0x18) 64 = 0 :=
      (F400400.row40042e.step inv.endpoint.refined.machine sel ip step).1.writes
    have base : s.regValue .rbp = 0x451080 := LibStores.rbp_body_src inv src sel (by rw [ip]; decide) (by rw [ip]; decide)
    rw [base] at word
    exact word
  · obtain ⟨row,_⟩ := F4005f0.step400628 inv sel ip step
    refine ⟨⟨row.current.trans sel.1,row.task ▸ sel.2⟩,?_⟩
    exact (F4005f0.row400628.step inv.endpoint.refined.machine sel ip step).1.writes
  · obtain ⟨row,_⟩ := F400980P0.step400b4b inv sel ip step
    refine ⟨⟨row.current.trans sel.1,row.task ▸ sel.2⟩,?_⟩
    exact (F400980P0.row400b4b.step inv.endpoint.refined.machine sel ip step).1.writes
  · obtain ⟨row,_⟩ := F4011a0P10.step403874 inv sel ip step
    refine ⟨⟨row.current.trans sel.1,row.task ▸ sel.2⟩,?_⟩
    have word : memLoad u.external (s.regValue .rbx + 0x3058) 64 = 0 :=
      (F4011a0P10.row403874.step inv.endpoint.refined.machine sel ip step).1.writes
    have base : s.regValue .rbx = 0x44e040 := collect_rbx inv src sel (by rw [ip]; rfl)
    rw [base] at word
    exact word
  · obtain ⟨row,_⟩ := F4011a0P10.step4039a1 inv sel ip step
    refine ⟨⟨row.current.trans sel.1,row.task ▸ sel.2⟩,?_⟩
    have word : memLoad u.external (s.regValue .rbx + 0x3058) 64 = 0 :=
      (F4011a0P10.row4039a1.step inv.endpoint.refined.machine sel ip step).1.writes
    have base : s.regValue .rbx = 0x44e040 := Session.rbx_err_src inv src (here_capture sel)
        ⟨⟨0x40398d,0x4039a1,[]⟩,by decide,by change _ ≤ s.RIP.toNat; rw [ip]; decide,
          by change s.RIP.toNat ≤ _; rw [ip]; decide,List.nil_prefix⟩
    rw [base] at word
    exact word

end ProvableZdr.Gate.Proof.QuietRest.ParentKill
