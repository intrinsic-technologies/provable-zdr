import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentAttestSwitch
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ModelWriteChild
import ProvableZdr.Gate.Proof.Sub.Kept.RegRows.R4011a0P00

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire.Ready
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs X86 X86Proofs CallSetup Census Sub.Kept

abbrev chain : List Nat := [0x400020,0x400e45]

private def tagRow : Row where
  anchors := [.at 0x400e3e]
  live := [⟨0x400e43,0x400e45,[]⟩,⟨0x400014,0x400020,[0x400e45]⟩,
    ⟨0x4011a0,0x4011ba,chain⟩,⟨0x4012ad,0x4012bf,chain⟩]
  regs := [.rdx]

private def indexRow : Row where
  anchors := [.at 0x4011b4 chain]
  live := [⟨0x4011b7,0x4011ba,chain⟩]
  regs := [.rax]

set_option maxRecDepth 65536 in
private theorem tag_closed : tagRow.closed = true := by kept_closed tagRow
set_option maxRecDepth 65536 in
private theorem index_closed : indexRow.closed = true := by kept_closed indexRow

private theorem tag_at {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) (sel : Control.selected s)
    (pc : s.RIP = 0x4011b4 ∨ s.RIP = 0x4012b3 ∨ s.RIP = 0x4012bf) (under : chain <+: callSites h) : s.regValue .rdx = 0x85 := by
  have here : ∃ p ∈ tagRow.live, onSpan h (Machine.ThreadContext.capture s) p := by
    rcases pc with ip | ip
    · exact ⟨⟨0x4011a0,0x4011ba,chain⟩,by decide,by change 0x4011a0 ≤ s.RIP.toNat; rw [ip]; decide,
        by change s.RIP.toNat ≤ 0x4011ba; rw [ip]; decide,under⟩
    · rcases ip with ip | ip <;> exact ⟨⟨0x4012ad,0x4012bf,chain⟩,by decide,by change 0x4012ad ≤ s.RIP.toNat; rw [ip]; decide,
        by change s.RIP.toNat ≤ 0x4012bf; rw [ip]; decide,under⟩
  obtain ⟨pre,e,_,rest,i,split,inv0,dec,on,anch,regs,_⟩ := Row.holds_regs_src tagRow tag_closed
    (by simp [tagRow]) rfl (by simp [tagRow]) inv src _ (.inl (Control.activeContext sel.1 sel.2)) here
  rcases anch with ⟨_,p,mem,lo,hi,_⟩ | ⟨_,bad,_⟩
  · obtain rfl := List.mem_singleton.mp mem
    have ip : e.before.RIP = 0x400e3e := BitVec.eq_of_toNat_eq (Nat.le_antisymm hi lo)
    have same : s.regValue .rdx = e.after.regValue .rdx := regs .rdx (by decide)
    exact same.trans (F400980P1.row400e3e.step inv0.endpoint.refined.machine on ip (PhaseSrc.anchor_step inv split dec)).1.writes
  · simp [tagRow] at bad

private theorem index_at {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP = 0x4011ba) (under : chain <+: callSites h) : s.regValue .rax = 0x84 := by
  obtain ⟨pre,e,_,rest,i,split,inv0,dec,on,anch,regs,_⟩ := Row.holds_regs_src indexRow index_closed
    (by simp [indexRow]) rfl (by simp [indexRow]) inv src _ (.inl (Control.activeContext sel.1 sel.2))
    ⟨_,List.mem_singleton_self _,by change 0x4011b7 ≤ s.RIP.toNat; rw [pc]; decide,
      by change s.RIP.toNat ≤ 0x4011ba; rw [pc]; decide,under⟩
  rcases anch with ⟨_,p,mem,lo,hi,callers⟩ | ⟨_,bad,_⟩
  · obtain rfl := List.mem_singleton.mp mem
    have ip : e.before.RIP = 0x4011b4 := BitVec.eq_of_toNat_eq (Nat.le_antisymm hi lo)
    have tag := tag_at inv0 (src_prefix src split) on (.inl ip) callers
    have changed := (dispatcher_lea_effect inv0.endpoint.refined.machine on ip (PhaseSrc.anchor_step inv split dec)).2.1
    have same : s.regValue .rax = e.after.regValue .rax := regs .rax (by decide)
    rw [same,changed,tag]; decide
  · simp [indexRow] at bad

set_option maxRecDepth 65536 in
theorem ja {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) (sel : Control.selected s)
    (pc : s.RIP = 0x4011ba) (under : chain <+: callSites h) : condHolds 7 (StatusFlags.ofRFLAGS s.RFLAGS) = true := by
  have value := index_at inv src sel pc under
  obtain ⟨_,e,_,_,inv0,_,on,num,step,cap⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.Pid1Entries.ModelWriteChild
    ProvableZdr.Gate.Proof.Pid1Entries.ModelFile.previous) (q := 0x4011b7) inv src sel (congrArg BitVec.toNat pc)
      (by decide +kernel) (by decide)
  have ip : e.before.RIP = 0x4011b7 := BitVec.eq_of_toNat_eq num
  have eq : s.regValue .rax = e.after.regValue .rax := congrArg (fun c => c.get .rax) cap
  rw [eq,(dispatcher_cmp_effect inv0.endpoint.refined.machine on ip step).2.1] at value
  have eff := (F4011a0P00.row4011b7.step inv0.endpoint.refined.machine on ip step).1
  have cf : (StatusFlags.ofRFLAGS e.after.RFLAGS).CF = (cmpSpec ((e.before.regValue .rax).setWidth 32) 5).CF := eff.flags.1
  have zf : (StatusFlags.ofRFLAGS e.after.RFLAGS).ZF = (cmpSpec ((e.before.regValue .rax).setWidth 32) 5).ZF := eff.flags.2.2.2.1
  rw [show s.RFLAGS = e.after.RFLAGS from congrArg Machine.ThreadContext.RFLAGS cap,condHolds_7,cf,zf,value]; decide

set_option maxRecDepth 65536 in
theorem je {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) (sel : Control.selected s)
    (pc : s.RIP = 0x4012b3) (under : chain <+: callSites h) : condHolds 4 (StatusFlags.ofRFLAGS s.RFLAGS) = false := by
  have value := tag_at inv src sel (.inr (.inl pc)) under
  obtain ⟨_,e,_,_,inv0,_,on,num,step,cap⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.Pid1Entries.ModelWriteChild
    ProvableZdr.Gate.Proof.Pid1Entries.ModelFile.previous) (q := 0x4012ad) inv src sel (congrArg BitVec.toNat pc)
      (by decide +kernel) (by decide)
  have ip : e.before.RIP = 0x4012ad := BitVec.eq_of_toNat_eq num
  have eq : s.regValue .rdx = e.after.regValue .rdx := congrArg (fun c => c.get .rdx) cap
  rw [eq,RegRows.R4011a0P00.reg4012ad inv0 on (congrArg BitVec.toNat ip) step .rdx (by decide)] at value
  have eff := (F4011a0P00.row4012ad.step inv0.endpoint.refined.machine on ip step).1
  have zf : (StatusFlags.ofRFLAGS e.after.RFLAGS).ZF = (cmpSpec ((e.before.regValue .rdx).setWidth 32) 0x82).ZF := eff.flags.2.2.2.1
  rw [show s.RFLAGS = e.after.RFLAGS from congrArg Machine.ThreadContext.RFLAGS cap,condHolds_4,zf,value]; decide

set_option maxRecDepth 65536 in
theorem jne {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) (sel : Control.selected s)
    (pc : s.RIP = 0x4012bf) (under : chain <+: callSites h) : condHolds 5 (StatusFlags.ofRFLAGS s.RFLAGS) = false := by
  have value := tag_at inv src sel (.inr (.inr pc)) under
  obtain ⟨_,e,_,_,inv0,_,on,num,step,cap⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.Pid1Entries.ModelWriteChild
    ProvableZdr.Gate.Proof.Pid1Entries.ModelFile.previous) (q := 0x4012b9) inv src sel (congrArg BitVec.toNat pc)
      (by decide +kernel) (by decide)
  have ip : e.before.RIP = 0x4012b9 := BitVec.eq_of_toNat_eq num
  have eq : s.regValue .rdx = e.after.regValue .rdx := congrArg (fun c => c.get .rdx) cap
  rw [eq,RegRows.R4011a0P00.reg4012b9 inv0 on (congrArg BitVec.toNat ip) step .rdx (by decide)] at value
  have eff := (F4011a0P00.row4012b9.step inv0.endpoint.refined.machine on ip step).1
  have zf : (StatusFlags.ofRFLAGS e.after.RFLAGS).ZF = (cmpSpec ((e.before.regValue .rdx).setWidth 32) 0x85).ZF := eff.flags.2.2.2.1
  rw [show s.RFLAGS = e.after.RFLAGS from congrArg Machine.ThreadContext.RFLAGS cap,condHolds_5,zf,value]; decide

end ProvableZdr.Gate.Proof.QuietRest.ParentWire.Ready
