import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentFrameSites
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentReadyArms

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire.Ready
open Spec Spec.Gate LinuxUser LinuxUserProofs Pid1Entries Sub.Kept

/-- The READY entry and the eight exits of the other dispatcher arms are
the only ways to reach the tail returning to the READY write. -/
private def tailRow : Row where
  anchors := [
    ⟨0x400e30,0x400e30,[]⟩,
    ⟨0x402bd1,0x402bd1,chain⟩,
    ⟨0x4030db,0x4030db,chain⟩,
    ⟨0x4030e6,0x4030e6,chain⟩,
    ⟨0x40310c,0x40310c,chain⟩,
    ⟨0x403221,0x403221,chain⟩,
    ⟨0x4032c2,0x4032c2,chain⟩,
    ⟨0x403af8,0x403af8,chain⟩,
    ⟨0x4057dd,0x4057dd,chain⟩]
  live := [
    ⟨0x400e37,0x400e5f,[]⟩,
    ⟨0x4011a0,0x4011ba,chain⟩,
    ⟨0x4012ad,0x401327,chain⟩,
    ⟨0x402bd8,0x402bda,chain⟩,
    ⟨0x4057e4,0x4057f5,chain⟩,
    ⟨0x400047,0x400082,[0x40003e,0x400e45]⟩,
    ⟨0x400014,0x400046,[0x400e45]⟩]
set_option maxRecDepth 65536 in
private theorem closed : tailRow.closed = true := by kept_closed tailRow

private theorem only_ready {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (anch : ∃ p ∈ tailRow.anchors, onSpan h (Machine.ThreadContext.capture s) p) :
    s.RIP.toNat = 0x400e30 := by
  obtain ⟨p,pm,l,u,under⟩ := anch
  have cover : ∀ p ∈ tailRow.anchors, p.lo = p.hi ∧
      (p.lo = 0x400e30 ∨ ∃ q ∈ readyArms.live, q.lo ≤ p.lo ∧ p.hi ≤ q.hi ∧ q.chain <+: p.chain) :=
    by decide +kernel
  obtain ⟨eq,good | ⟨q,qm,ql,qu,qc⟩⟩ := cover p pm
  · exact (Nat.le_antisymm (eq ▸ u) l).trans good
  · exact (arms_never inv src (here_capture sel) ⟨q,qm,Nat.le_trans ql l,Nat.le_trans u qu,qc.trans under⟩).elim

/-- The READY entry and its AES call set the same observer site. None of the
other eight arm exits can occur under the READY call chain. -/
theorem frame_site {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP = 0x400e5f) : siteAt h s = .ready := by
  let main : Span := ⟨0x400e37,0x400e5f,[]⟩
  obtain ⟨pre,e,v,rest,i,split,prior,dec,active,anch,_,_,stay,_⟩ := Row.holds_regs_src _ closed
    (by simp [tailRow]) rfl (by simp [tailRow]) inv src _ (here_capture sel)
    ⟨main,by decide,by change 0x400e37 ≤ s.RIP.toNat; rw [pc]; decide,
      by change s.RIP.toNat ≤ 0x400e5f; rw [pc]; decide,List.nil_prefix⟩
  rcases anch with ⟨_,anchor⟩ | ⟨_,bad,_⟩
  · have ip := only_ready prior (src_prefix src split) active anchor
    have mark : enterSite e.before = some .ready := by
      simp [enterSite,active.1,active.2,ip,ReleasePC.failHeaders]
    have valid : ∀ p ∈ tailRow.live ++ tailRow.anchors, ∀ n ∈ QuietPid1.sitePCs, p.lo ≤ n → n ≤ p.hi →
        n = 0x400e30 ∨ n = 0x401319 := by decide +kernel
    have folds (xs : List Edge) (ok : ∀ x ∈ xs, ∀ t, enterSite x.before = some t → t = .ready) :
        xs.foldl (fun site x => (enterSite x.before).getD site) .ready = .ready :=
      (privconst% ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentFrameSites
        ProvableZdr.Gate.Proof.QuietRest.ParentWire.fold_marker) _ xs ok
    have clear : enterSite s = none := enterSite_none_of_quiet (by rw [pc]; decide)
    simp only [siteAt,clear,Option.getD_none,split,List.foldl_append,List.foldl_cons,mark,Option.getD_some]
    apply folds
    intro x hx t found
    obtain ⟨on,hit⟩ := QuietPid1.enterSite_some (s := x.before) (by simp [found])
    obtain ⟨a,b,part⟩ := List.append_of_mem hx
    obtain ⟨p,pm,l,u,_⟩ := stay a x b part _ (here_capture on) (List.all_eq_true.mp QuietPid1.sitePCs_reached _ hit)
    rcases valid p pm x.before.RIP.toNat hit l u with rip | rip <;>
      simpa [enterSite,on.1,on.2,rip,ReleasePC.failHeaders] using found.symm
  · simp [tailRow] at bad

end ProvableZdr.Gate.Proof.QuietRest.ParentWire.Ready
