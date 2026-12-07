import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentArmKey
import ProvableZdr.Gate.Proof.Sub.Kept.R14Steps
import ProvableZdr.Gate.Proof.Sub.MTruncate.Transfers
import ProvableZdr.Gate.Contracts.CallSetup.DispatcherSource
import ProvableZdr.Gate.Contracts.CallSetup.DispatcherRun

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire.Attest
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs X86 X86Proofs CallSetup Census Sub.Kept

abbrev chain : List Nat := [0x400020,0x400d48]
abbrev Earlier (h : List Edge) := ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before

private def tagRow : Row where
  anchors := [.at 0x400d40]
  live := [⟨0x400d45,0x400d48,[]⟩,⟨0x400014,0x400020,[0x400d48]⟩,⟨0x4011a0,0x4011b4,chain⟩]
  regs := [.rdx]

private def indexRow : Row where
  anchors := [.at 0x4011b4 chain]
  live := [⟨0x4011b7,0x4011c0,chain⟩]
  regs := [.rax]

set_option maxRecDepth 65536 in
private theorem tag_closed : tagRow.closed = true := by kept_closed tagRow

set_option maxRecDepth 65536 in
private theorem index_closed : indexRow.closed = true := by kept_closed indexRow

private theorem tag_at_lea {h s w} (inv : Invariant installed h s w) (parts : Parts h s)
    (earlier : Earlier h) (sel : Control.selected s) (pc : s.RIP.toNat = 0x4011b4) (under : chain <+: callSites h) :
    s.regValue .rdx = 1 := by
  obtain ⟨pre,e,_,rest,i,split,inv0,dec,on,anch,regs,_⟩ := Row.holds_of_regs tagRow tag_closed
    (by simp [tagRow]) rfl (by simp [tagRow]) inv parts earlier _ (Or.inl (Control.activeContext sel.1 sel.2))
    ⟨⟨0x4011a0,0x4011b4,chain⟩,by decide, by change 0x4011a0 ≤ s.RIP.toNat; omega,
      by change s.RIP.toNat ≤ 0x4011b4; omega,under⟩
  rcases anch with ⟨_,p,mem,lower,upper,_⟩ | ⟨_,bad,_⟩
  · obtain rfl := List.mem_singleton.mp mem
    have ip : e.before.RIP = 0x400d40 := BitVec.eq_of_toNat_eq (Nat.le_antisymm upper lower)
    have same : s.regValue .rdx = e.after.regValue .rdx := regs .rdx (by decide)
    exact same.trans (F400980P1.row400d40.step inv0.endpoint.refined.machine on ip (PhaseSrc.anchor_step inv split dec)).1.writes
  · simp [tagRow] at bad

theorem index_zero {h s w} (inv : Invariant installed h s w) (parts : Parts h s) (earlier : Earlier h)
    (sel : Control.selected s) (zone : 0x4011b7 ≤ s.RIP.toNat ∧ s.RIP.toNat ≤ 0x4011c0)
    (under : chain <+: callSites h) : s.regValue .rax = 0 := by
  obtain ⟨pre,e,v,rest,i,split,inv0,dec,on,anch,regs,_⟩ := Row.holds_of_regs indexRow index_closed
    (by simp [indexRow]) rfl (by simp [indexRow]) inv parts earlier _ (Or.inl (Control.activeContext sel.1 sel.2))
    ⟨_,List.mem_singleton_self _,zone.1,zone.2,under⟩
  rcases anch with ⟨_,p,mem,lower,upper,callers⟩ | ⟨_,bad,_⟩
  · obtain rfl := List.mem_singleton.mp mem
    have ip : e.before.RIP.toNat = 0x4011b4 := Nat.le_antisymm upper lower
    have old := tag_at_lea inv0 (earlier split) (fun {a x b} eq =>
      earlier (pre := a) (x := x) (tail := b ++ e :: rest) (by simp [split,eq])) on ip callers
    obtain ⟨_,changed,_⟩ := dispatcher_lea_effect inv0.endpoint.refined.machine on (BitVec.eq_of_toNat_eq ip)
      (PhaseSrc.anchor_step inv split dec)
    have same : s.regValue .rax = e.after.regValue .rax := regs .rax (by decide)
    rw [same,changed,old]; decide
  · simp [indexRow] at bad

private def cmpPath : InstructionPath := ⟨fun j => if j = 0 then 0x4011b7 else 0x4011ba,1⟩

set_option maxRecDepth 65536 in
private theorem cmp_clear : ProtectedInterior cmpPath := by unfold ProtectedInterior; decide +kernel

/-- Under record_phase's ATTEST caller, the CMP precedes the JA even across scheduling. -/
theorem guard_falls {h s w} (inv : Invariant installed h s w) (parts : Parts h s) (earlier : Earlier h)
    (sel : Control.selected s) (pc : s.RIP = 0x4011ba) (under : chain <+: callSites h) :
    condHolds 7 (StatusFlags.ofRFLAGS s.RFLAGS) = false := by
  have zero := index_zero inv parts earlier sel (by rw [pc]; decide) under
  have machines : ∀ x ∈ h, MachineInv x.before := by
    intro x mem
    obtain ⟨pre,tail,split⟩ := List.append_of_mem mem
    exact (earlier split).machine
  have past : PriorTransfers h := Sub.MTruncate.priorTransfers_of_machines inv machines
  obtain ⟨pre,suffix,eq,trace,_⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.Kept.R14Steps
    ProvableZdr.Gate.Proof.Sub.Kept.R14.visible_history_of_prior) past inv cmp_clear
    (by decide) (fun j lt => by have : j = 0 := by change j < 1 at lt; omega
                                subst j; decide)
    ⟨_,Control.activeContext sel.1 sel.2,pc⟩
  change suffix.filterMap parentInstruction = [0x4011b7] at trace
  obtain ⟨before,e,tail,parts',_,mark,rest⟩ := List.filterMap_eq_cons_iff.mp trace
  have split : h = (pre ++ before) ++ e :: tail := by simp [eq,parts']
  obtain ⟨_,dec,on,atCmp⟩ := parentInstruction_source mark
  obtain ⟨v,snap⟩ := inv.prefix (pre ++ before).length e (by simp [split])
  have inv0 : Invariant installed (pre ++ before) e.before v := by
    rw [split, List.take_left] at snap
    exact snap
  obtain ⟨actual,path⟩ := last_segment (e := e) (split ▸ inv.reached)
  rw [dec] at actual
  obtain ⟨tables,unchanged,_⟩ := dispatcher_cmp_effect inv0.endpoint.refined.machine on atCmp actual
  have cap := (privconst% ProvableZdr.Gate.Proof.Sub.Kept.R14Steps
    ProvableZdr.Gate.Proof.Sub.Kept.R14.ctx_of_selected_idle) Receive.pid1VisibleKept_closed machines inv (back := [])
    (by rw [List.append_nil]; exact split) (Receive.selected_of_tables on tables)
    (List.filterMap_eq_nil_iff.mp rest) path sel
  have afterZero : e.before.regValue .rax = 0 := by
    have same : s.regValue .rax = e.after.regValue .rax := congrArg (fun c => c.get .rax) cap
    rw [same,unchanged] at zero
    exact zero
  have eff := (F4011a0P00.row4011b7.step inv0.endpoint.refined.machine on atCmp actual).1
  have cf : (StatusFlags.ofRFLAGS e.after.RFLAGS).CF = (cmpSpec ((e.before.regValue .rax).setWidth 32) 5).CF := eff.flags.1
  have zf : (StatusFlags.ofRFLAGS e.after.RFLAGS).ZF = (cmpSpec ((e.before.regValue .rax).setWidth 32) 5).ZF := eff.flags.2.2.2.1
  rw [show s.RFLAGS = e.after.RFLAGS from congrArg Machine.ThreadContext.RFLAGS cap,condHolds_7,cf,zf,afterZero]
  decide

end ProvableZdr.Gate.Proof.QuietRest.ParentWire.Attest
