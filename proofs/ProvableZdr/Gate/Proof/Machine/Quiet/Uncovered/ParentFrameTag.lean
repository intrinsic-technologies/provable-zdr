import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentFrameSites
import ProvableZdr.Gate.Contracts.Receive.LoadBlock
import ProvableZdr.Gate.Contracts.Reply.EdgeCut

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86Proofs CallSetup Census Sub.Kept Pid1Entries

private def tagPath (i : Fin 3) : Nat × Nat × Nat × UInt8 :=
  (#v[(0x400d56,0x400d60,0x400d88,0x81),(0x401061,0x401068,0x401074,0x84),
    (0x401150,0x401157,0x401163,0x84)] : Vector (Nat × Nat × Nat × UInt8) 3)[i]

private def tagRow (i : Fin 3) : Row where
  anchors := [.at (tagPath i).1]
  live := [⟨(tagPath i).2.1,(tagPath i).2.2.1,[]⟩]
  bytes := [(0x5510e4,0x5510e5)]

set_option maxRecDepth 65536 in
private theorem closed (i : Fin 3) : (tagRow i).closed = true := by revert i; decide +kernel

private theorem fail_word {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP = 0x401061 ∨ s.RIP = 0x401150) : s.regValue .rax = 0x8431475a := by
  rcases pc with pc | pc
  · obtain ⟨_,e,_,_,ix,_,on,atX,run,cap⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.Pid1Entries.ModelWriteChild
      ProvableZdr.Gate.Proof.Pid1Entries.ModelFile.previous) (q := 0x40105c) inv src sel (congrArg BitVec.toNat pc)
        (by decide +kernel) (by decide)
    have val : s.regValue .rax = e.after.regValue .rax := congrArg (fun c => c.get .rax) cap
    exact val.trans (F400980P2.row40105c.step ix.endpoint.refined.machine on (BitVec.eq_of_toNat_eq atX) run).1.writes
  · obtain ⟨_,e,_,_,ix,_,on,atX,run,cap⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.Pid1Entries.ModelWriteChild
      ProvableZdr.Gate.Proof.Pid1Entries.ModelFile.previous) (q := 0x40114b) inv src sel (congrArg BitVec.toNat pc)
        (by decide +kernel) (by decide)
    have val : s.regValue .rax = e.after.regValue .rax := congrArg (fun c => c.get .rax) cap
    exact val.trans (F400980P2.row40114b.step ix.endpoint.refined.machine on (BitVec.eq_of_toNat_eq atX) run).1.writes

private theorem store_tag (k : Fin 3) {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP.toNat = (tagPath k).1) (run : Engine.step P s (.run i) = .next u es)
    {g} (machine : Control.MachineControl g u) : Control.gateByte u 0x5510e4 = some (tagPath k).2.2.2 := by
  have cases_ : ∀ j : Fin 3, ((tagPath j).1 = 0x400d56 ∧ (tagPath j).2.2.2 = 0x81) ∨
      ((tagPath j).1 = 0x401061 ∧ (tagPath j).2.2.2 = 0x84) ∨
      ((tagPath j).1 = 0x401150 ∧ (tagPath j).2.2.2 = 0x84) := by decide
  rcases cases_ k with ⟨at_,tag⟩ | ⟨at_,tag⟩ | ⟨at_,tag⟩
  · have ip : s.RIP = 0x400d56 := BitVec.eq_of_toNat_eq (pc.trans at_)
    have eff := (F400980P1.row400d56.step inv.endpoint.refined.machine sel ip run).1
    have rr := (F400980P1.step400d56 inv sel ip run).1
    have active : Control.selected u := ⟨rr.current.trans sel.1,rr.task ▸ sel.2⟩
    have stored : memLoad u.external 0x5510e1 32 = 0x8131475a := eff.writes
    rw [tag]
    exact Receive.weights_bss_word_byte machine active 0x5510e1 0x8131475a#32 stored 3 (by decide) (by decide) (by decide)
  · have ip : s.RIP = 0x401061 := BitVec.eq_of_toNat_eq (pc.trans at_)
    have eff := (F400980P2.row401061.step inv.endpoint.refined.machine sel ip run).1
    have rr := (F400980P2.step401061 inv sel ip run).1
    have active : Control.selected u := ⟨rr.current.trans sel.1,rr.task ▸ sel.2⟩
    have stored : memLoad u.external 0x5510e1 64 = s.regValue .rax := eff.writes
    rw [fail_word inv src sel (.inl ip)] at stored
    rw [tag]
    exact Receive.stored_word_bytes machine active 0x5510e1 _ stored (by decide) (by decide) 3 (by decide)
  · have ip : s.RIP = 0x401150 := BitVec.eq_of_toNat_eq (pc.trans at_)
    have eff := (F400980P2.row401150.step inv.endpoint.refined.machine sel ip run).1
    have rr := (F400980P2.step401150 inv sel ip run).1
    have active : Control.selected u := ⟨rr.current.trans sel.1,rr.task ▸ sel.2⟩
    have stored : memLoad u.external 0x5510e1 64 = s.regValue .rax := eff.writes
    rw [fail_word inv src sel (.inr ip)] at stored
    rw [tag]
    exact Receive.stored_word_bytes machine active 0x5510e1 _ stored (by decide) (by decide) 3 (by decide)

private theorem tag_at (k : Fin 3) {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP.toNat = (tagPath k).2.2.1) :
    Control.gateByte s 0x5510e4 = some (tagPath k).2.2.2 := by
  have bounds : ∀ j : Fin 3, (tagPath j).2.1 ≤ (tagPath j).2.2.1 := by decide
  have calls : ∀ j : Fin 3, ∀ p ∈ (tagRow j).live, PhaseSrc.noSys p = true ∧ PhaseSrc.noCrypto p = true := by decide +kernel
  obtain ⟨pre,e,_,rest,i,split,prior,dec,on,anch,_,bytes,_⟩ := Row.holds_of_parts _ (closed k)
    (by simp [tagRow]) (fun p mem => PhaseSrc.calls_quiet (calls k p mem).1 (calls k p mem).2)
    (by simp [tagRow]) inv (parts_of_src src) (past_of_src src) _ (here_capture sel)
    ⟨_,List.mem_singleton_self _,pc ▸ bounds k,Nat.le_of_eq pc,List.nil_prefix⟩
  rcases anch with ⟨_,p,mem,lo,hi,_⟩ | ⟨_,bad,_⟩
  · obtain rfl := List.mem_singleton.mp mem
    have ip : e.before.RIP.toNat = (tagPath k).1 := Nat.le_antisymm hi lo
    obtain ⟨_,after⟩ := Contracts.Reply.after_edge inv split
    exact (bytes _ ⟨(0x5510e4,0x5510e5),by simp [tagRow],by decide⟩).trans
      (store_tag k prior (src_prefix src split) on ip (PhaseSrc.anchor_step inv split dec) after.endpoint.refined.machine)
  · simp [tagRow] at bad

theorem doc_tag {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP = 0x400d88) : Control.gateByte s 0x5510e4 = some 0x81 :=
  tag_at 0 inv src sel (congrArg BitVec.toNat pc)

theorem fail_tag {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP = 0x401074 ∨ s.RIP = 0x401163) :
    Control.gateByte s 0x5510e4 = some 0x84 := by
  rcases pc with pc | pc
  · exact tag_at 1 inv src sel (congrArg BitVec.toNat pc)
  · exact tag_at 2 inv src sel (congrArg BitVec.toNat pc)

end ProvableZdr.Gate.Proof.QuietRest.ParentWire
