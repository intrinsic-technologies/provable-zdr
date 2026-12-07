import ProvableZdr.Gate.Proof.Sub.EmitCuts.RetryReturn
import ProvableZdr.Gate.Proof.Sub.Kept.SlotLoops.StepsCore
import ProvableZdr.Gate.Census.Rows.F4005f0
import ProvableZdr.Gate.Contracts.Receive.WeightsHelpers
import ProvableZdr.Gate.Contracts.Receive.LoadSym
import ProvableZdr.Gate.Proof.Sub.Kept.BodyLengthCore

namespace ProvableZdr.Gate.Proof.Sub.EmitCuts.CleanupReturn
open Spec Spec.Gate LinuxUser LinuxUser.Machine Census CallSetup Kept X86 X86Proofs

private def returned : Row where
  anchors := [.at 0x40034b [0x400951]]
  live := [.at 0x400956]
  regs := [.rax]

set_option maxRecDepth 100000 in
private theorem result_at_cmp {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP.toNat = 0x400956) : s.regValue .rax ≠ -4 := by
  obtain ⟨g,e,_,rest,i,cut,old,dec,on,anchor,regs,_⟩ :=
    Row.holds_regs_src returned (by decide +kernel) (by simp [returned]) rfl (by simp [returned]) inv src
      _ (.inl (Control.activeContext sel.1 sel.2))
      ⟨_,List.mem_cons_self,by change 0x400956 ≤ s.RIP.toNat; omega,by change s.RIP.toNat ≤ 0x400956; omega,List.nil_prefix⟩
  obtain ⟨_,p,hp,lo,hi,_⟩ | ⟨p,hp,_⟩ := anchor
  · cases List.mem_singleton.mp hp
    have ip : e.before.RIP = 0x40034b := BitVec.eq_of_toNat_eq (Nat.le_antisymm hi lo)
    have keep := RegRows.R400330.reg40034b old on (by rw [ip]; rfl)
      (dec ▸ (PhaseSrc.reached_link inv.reached cut).2.2) .rax (by decide)
    have same : s.regValue .rax = e.before.regValue .rax := (regs _ List.mem_cons_self).trans keep
    rw [same]
    exact sleep_ret_not_interrupted old (src_prefix src cut) on ip
  · simp [returned] at hp

private theorem cmp_step : SlotLoops.OwnStep 0x400956 fun t u =>
    (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (t.regValue .rax == (-4 : BitVec 64)) := by
  apply SlotLoops.ownStep_of_row F4005f0.row400956 rfl
  intro t u bits effect
  have zf : (StatusFlags.ofRFLAGS u.RFLAGS).ZF =
      (cmpSpec (t.regValue .rax) ((0xfc : BitVec 8).signExtend 64)).ZF := effect.flags.2.2.2.1
  rw [zf, Receive.cmpSpec_zf]
  rfl

private def remainder : Row where
  anchors := [.at 0x40095a]
  live := [⟨0x40095c,0x400970,[]⟩]

set_option maxRecDepth 100000 in
/-- The cleanup branch following a sleep skips the remainder-copy instructions.
Only the previous CMP can provide its flags, and the saved result excludes EINTR. -/
theorem no_remainder_copy {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (lo : 0x40095c ≤ s.RIP.toNat) (hi : s.RIP.toNat ≤ 0x400970) : False := by
  obtain ⟨g,e,_,rest,i,cut,prior,dec,active,anchor,_,_,stay,_⟩ :=
    Row.holds_regs_src remainder (by decide +kernel) (by simp [remainder]) rfl (by simp [remainder]) inv src
      _ (.inl (Control.activeContext sel.1 sel.2)) ⟨_,List.mem_cons_self,lo,hi,List.nil_prefix⟩
  obtain ⟨_,p,hp,loB,hiB,_⟩ | ⟨p,hp,_⟩ := anchor
  · cases List.mem_singleton.mp hp
    have ip : e.before.RIP.toNat = 0x40095a := Nat.le_antisymm hiB loB
    have facts := src_prefix src cut
    obtain ⟨k,x,_,_,split,onCmp,pcCmp,atCmp,flags,cap⟩ :=
      SlotLoops.prev_step_src prior facts active ip (prev := 0x400956) (by decide +kernel) cmp_step
    have value := result_at_cmp atCmp (src_prefix facts split) onCmp pcCmp
    have low : (StatusFlags.ofRFLAGS e.before.RFLAGS).ZF = false := by
      rw [SlotLoops.flags_of_cap cap, flags, beq_eq_false_iff_ne.mpr value]
    have branch := (PhaseSrc.reached_link inv.reached cut).2.2
    obtain ⟨_,ext,_,dst⟩ := Receive.jumpForm_step_exact (.jcc8 5 0xc4)
      prior.endpoint.refined.machine active (by rw [ip]; decide) (by rw [ip]; decide)
      (by rw [show e.before.RIP = 0x40095a from BitVec.eq_of_toNat_eq ip]; decide +kernel) (dec ▸ branch)
    have jumped : e.after.RIP = 0x400920 := by
      rw [dst,show e.before.RIP = 0x40095a from BitVec.eq_of_toNat_eq ip]
      change (if !(StatusFlags.ofRFLAGS e.before.RFLAGS).ZF then _ else _) = _
      rw [low]
      rfl
    have on : Control.selected e.after := by unfold Control.selected; rw [ext]; exact active
    obtain ⟨g',pos⟩ := after_anchor_on (r := remainder) inv (here_capture sel)
      ⟨_,List.mem_cons_self,lo,hi,List.nil_prefix⟩ cut stay on
      (by rw [jumped]; decide +kernel)
    exact not_on_of_all (L := remainder.live ++ remainder.anchors) (pc := 0x400920)
      (by decide) (by change e.after.RIP.toNat = _; rw [jumped]; rfl) pos
  · simp [remainder] at hp

end ProvableZdr.Gate.Proof.Sub.EmitCuts.CleanupReturn
