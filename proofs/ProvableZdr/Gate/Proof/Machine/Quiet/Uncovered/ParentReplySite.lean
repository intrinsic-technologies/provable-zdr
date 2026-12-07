import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentFrameSites
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentFailHistory

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86Proofs CallSetup Census Pid1Entries Sub.Kept
open Sub.Pid1FdSources (setter_own inv_at)

private def afterJump : Row where
  anchors := [.at 0x400ed2]
  live := [⟨0x400ed8,0x400f7d,[]⟩,⟨0x400330,0x40034b,[0x400f56]⟩]

set_option maxRecDepth 65536 in
private theorem closed : afterJump.closed = true := by kept_closed afterJump

/-- The successful side of the launch-return sign test installed the reply site.
Every subsequent marker-free edge through the release sleep preserves it. -/
theorem rep_frame_site {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP = 0x400f76) : siteAt h s = .reply := by
  let main : Span := ⟨0x400ed8,0x400f7d,[]⟩
  have here : ∃ p ∈ afterJump.live, onSpan h (ThreadContext.capture s) p :=
    ⟨main,by decide,by change 0x400ed8 ≤ s.RIP.toNat; rw [pc]; decide,
      by change s.RIP.toNat ≤ 0x400f7d; rw [pc]; decide,List.nil_prefix⟩
  obtain ⟨pre,e,_,rest,i,split,prior,dec,on,anch,_,_,stay,_⟩ := Row.holds_regs_src _ closed
    (by simp [afterJump]) rfl (by simp [afterJump]) inv src _ (here_capture sel) here
  rcases anch with ⟨_,p,mem,lo,hi,_⟩ | ⟨_,bad,_⟩
  · obtain rfl := List.mem_singleton.mp mem
    have ip : e.before.RIP = 0x400ed2 := BitVec.eq_of_toNat_eq (Nat.le_antisymm hi lo)
    obtain ⟨_,ext,_,dest⟩ := Receive.jumpForm_step_exact (.jcc32 8 0xffffface) prior.endpoint.refined.machine on
      (by rw [ip]; decide) (by rw [ip]; decide) (by rw [ip]; decide +kernel) (PhaseSrc.anchor_step inv split dec)
    have after : Control.selected e.after := by simpa only [Control.selected,ext] using on
    change e.after.RIP = (if condHolds 8 _ then _ else _) at dest
    have sf : (StatusFlags.ofRFLAGS e.before.RFLAGS).SF = false := by
      cases eq : (StatusFlags.ofRFLAGS e.before.RFLAGS).SF with
      | false => rfl
      | true =>
        have neg : e.after.RIP = 0x4009a6 := by
          have target : (JumpForm.jcc32 8 0xffffface).target 0x400ed2 = 0x4009a6 := by decide +kernel
          simpa only [condHolds_8,eq,ite_true,ip,target] using dest
        obtain ⟨_,p,pm,pos⟩ := after_anchor_on inv (here_capture sel) here split stay after
          (by rw [neg]; decide +kernel)
        exact (not_on_of_all (L := afterJump.live ++ afterJump.anchors) (pc := 0x4009a6)
          (by decide) (show (ThreadContext.capture e.after).RIP.toNat = _ from congrArg BitVec.toNat neg) ⟨p,pm,pos⟩).elim
    have src0 := src_prefix src split
    obtain ⟨start,x,idle,j,cut,dj,active,from_,shown,unmoved⟩ := setter_own prior src0 on (Q := [0x400ecf])
      (by rw [ip]; decide +kernel) (by rw [ip]; decide)
    obtain ⟨v,ix⟩ := inv_at prior cut
    have atX : x.before.RIP = 0x400ecf := BitVec.eq_of_toNat_eq (List.mem_singleton.mp from_)
    obtain ⟨eff,extX⟩ := Pid1Entries.plain F400980P1.row400ecf ix.endpoint.refined.machine active atX
      (PhaseSrc.anchor_step prior cut dj) (fun _ => rfl)
    have onX : Control.selected x.after := by simpa only [Control.selected,extX] using active
    have cap := Option.some.inj ((Control.activeContext onX.1 onX.2).symm.trans shown)
    have flag : (StatusFlags.ofRFLAGS x.after.RFLAGS).SF = (x.before.regValue .rax).msb := by
      have fld := eff.flags.2.2.2.2.1
      change _ = (x.before.regValue .rax &&& x.before.regValue .rax).msb at fld
      simpa only [BitVec.and_self] using fld
    have pos : (x.before.regValue .rax).msb = false := by
      rw [←flag, show x.after.RFLAGS = e.before.RFLAGS from congrArg ThreadContext.RFLAGS cap]; exact sf
    have mark : enterSite x.before = some .reply := by
      simp [enterSite,active.1,active.2,atX,pos,ReleasePC.failHeaders]
    have clean (y : Edge) (hy : y ∈ idle) : enterSite y.before = none := by
      cases m : enterSite y.before with
      | none => rfl
      | some t =>
        obtain ⟨sy,member⟩ := QuietPid1.enterSite_some (s := y.before) (by simp [m])
        have yp : y.before.RIP = e.before.RIP := congrArg ThreadContext.RIP
          (Option.some.inj ((Control.activeContext sy.1 sy.2).symm.trans (unmoved y hy).1))
        rw [yp,ip] at member; exact absurd member (by decide)
    have free : ∀ y ∈ rest, enterSite y.before = none := by
      intro y mem
      cases m : enterSite y.before with
      | none => rfl
      | some t =>
        obtain ⟨sy,member⟩ := QuietPid1.enterSite_some (s := y.before) (by simp [m])
        obtain ⟨a,b,part⟩ := List.append_of_mem mem
        obtain ⟨span,hit,l,u,_⟩ := stay a y b part _ (here_capture sy) (List.all_eq_true.mp QuietPid1.sitePCs_reached _ member)
        have apart := (show ∀ p ∈ afterJump.live ++ afterJump.anchors, ∀ n ∈ QuietPid1.sitePCs,
          ¬ (p.lo ≤ n ∧ n ≤ p.hi) by decide) _ hit _ member
        exact (apart ⟨l,u⟩).elim
    have eclear : enterSite e.before = none := enterSite_none_of_quiet (by rw [ip]; decide)
    have sclear : enterSite s = none := enterSite_none_of_quiet (by rw [pc]; decide)
    have skips (xs : List Edge) (init : Site) (off : ∀ y ∈ xs, enterSite y.before = none) :
        xs.foldl (fun site y => (enterSite y.before).getD site) init = init := by
      induction xs with
      | nil => rfl
      | cons y ys ih =>
        rw [List.foldl_cons,off y List.mem_cons_self,Option.getD_none]
        exact ih (fun z hz => off z (List.mem_cons_of_mem _ hz))
    simp only [siteAt,sclear,Option.getD_none,split,cut,List.foldl_append,List.foldl_cons,eclear,mark,
      Option.getD_some,skips _ _ clean,skips _ _ free]
  · simp [afterJump] at bad

end ProvableZdr.Gate.Proof.QuietRest.ParentWire
