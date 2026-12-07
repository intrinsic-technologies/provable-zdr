import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentLoadOpenOnly
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentLoadInputs

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire.Chunk
open Spec Spec.Gate LinuxUser LinuxUserProofs Sub.Kept

private def otherMarkers : Row where
  anchors := [
    ⟨0x4012ad,0x4012ad,[0x400020,0x400fce]⟩]
  live := [
    ⟨0x4012b3,0x401319,[0x400020,0x400fce]⟩,
    ⟨0x402bdf,0x402d1b,[0x400020,0x400fce]⟩,
    ⟨0x4032c7,0x403415,[0x400020,0x400fce]⟩,
    ⟨0x4036a8,0x40398d,[0x400020,0x400fce]⟩,
    ⟨0x403a61,0x403af3,[0x400020,0x400fce]⟩,
    ⟨0x405734,0x4057ce,[0x400020,0x400fce]⟩,
    ⟨0x405cea,0x405d3c,[0x400020,0x400fce]⟩,
    ⟨0x405d48,0x405d86,[0x400020,0x400fce]⟩,
    ⟨0x400280,0x400297,[0x40041a,0x403a64,0x400020,0x400fce]⟩,
    ⟨0x400280,0x400297,[0x40041a,0x405d69,0x400020,0x400fce]⟩,
    ⟨0x400260,0x400272,[0x400446,0x403a64,0x400020,0x400fce]⟩,
    ⟨0x400260,0x400272,[0x400446,0x405d69,0x400020,0x400fce]⟩,
    ⟨0x400220,0x400234,[0x4004c7,0x403a64,0x400020,0x400fce]⟩,
    ⟨0x400220,0x400234,[0x4004c7,0x405d69,0x400020,0x400fce]⟩,
    ⟨0x4066d0,0x406714,[0x402bfc,0x400020,0x400fce]⟩,
    ⟨0x400100,0x400117,[0x402c16,0x400020,0x400fce]⟩,
    ⟨0x400100,0x400117,[0x402c2e,0x400020,0x400fce]⟩,
    ⟨0x400100,0x400117,[0x402c3f,0x400020,0x400fce]⟩,
    ⟨0x4066d0,0x406714,[0x402c62,0x400020,0x400fce]⟩,
    ⟨0x400160,0x400170,[0x403379,0x400020,0x400fce]⟩,
    ⟨0x400220,0x400234,[0x403409,0x400020,0x400fce]⟩,
    ⟨0x400310,0x40032a,[0x4036db,0x400020,0x400fce]⟩,
    ⟨0x400200,0x400216,[0x4037a5,0x400020,0x400fce]⟩,
    ⟨0x400220,0x400234,[0x4037d9,0x400020,0x400fce]⟩,
    ⟨0x400220,0x400234,[0x4037fd,0x400020,0x400fce]⟩,
    ⟨0x400220,0x400234,[0x403821,0x400020,0x400fce]⟩,
    ⟨0x400330,0x40034b,[0x403849,0x400020,0x400fce]⟩,
    ⟨0x400280,0x400297,[0x403860,0x400020,0x400fce]⟩,
    ⟨0x400260,0x400272,[0x403895,0x400020,0x400fce]⟩,
    ⟨0x4000c0,0x4000d0,[0x4038d7,0x400020,0x400fce]⟩,
    ⟨0x4066d0,0x406714,[0x40390a,0x400020,0x400fce]⟩,
    ⟨0x4000c0,0x4000d0,[0x403954,0x400020,0x400fce]⟩,
    ⟨0x400400,0x400509,[0x403a64,0x400020,0x400fce]⟩,
    ⟨0x406580,0x40659f,[0x403af3,0x400020,0x400fce]⟩,
    ⟨0x4000c0,0x4000d0,[0x405781,0x400020,0x400fce]⟩,
    ⟨0x400400,0x400509,[0x405d69,0x400020,0x400fce]⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem closed : otherMarkers.closed = true := by kept_closed otherMarkers

private def markerTest (p : Span) (n : Nat) : Bool :=
  !p.has n || n == 0x400fb8 || otherMarkers.live.any fun q => q.has n && decide (q.chain <+: p.chain)

private theorem census : (loadCreateRow.live ++ loadCreateRow.anchors).all
    (fun p => QuietPid1.sitePCs.all (markerTest p)) = true := by decide +kernel

/-- At a site marker on the creating-open path the selected dispatch was LOAD. Every
other marker in its static interval needs the out-of-range branch of the switch. -/
theorem marker_on_create {h s w site} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (mark : enterSite s = some site) {p : Span} (member : p ∈ loadCreateRow.live ++ loadCreateRow.anchors)
    (pos : onSpan h (Machine.ThreadContext.capture s) p) : site = .load := by
  obtain ⟨sel,pc⟩ := QuietPid1.enterSite_some (s := s) (by simp [mark])
  have proof := List.all_eq_true.mp (List.all_eq_true.mp census _ member) _ pc
  simp only [markerTest,Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq] at proof
  rcases proof with (off | ip) | other
  · exact (PhaseSrc.not_has off pos.1 pos.2.1).elim
  · have eq : enterSite s = some .load := by simp [enterSite,sel.1,sel.2,ip,ReleasePC.failHeaders]
    exact Option.some.inj (mark.symm.trans eq)
  · exfalso
    obtain ⟨q,hit,ok⟩ := List.any_eq_true.mp other
    obtain ⟨bounded,short⟩ := Bool.and_eq_true_iff.mp ok
    have bounds := Bool.and_eq_true_iff.mp bounded
    have prefix_ : q.chain <+: p.chain := of_decide_eq_true short
    have within : onSpan h (Machine.ThreadContext.capture s) q :=
      ⟨of_decide_eq_true bounds.1,of_decide_eq_true bounds.2,prefix_.trans pos.2.2⟩
    obtain ⟨pre,e,_,tail,i,cut,prior,_,on,anchor,_⟩ := Row.holds_regs_src otherMarkers closed
      (by simp [otherMarkers]) rfl (by simp [otherMarkers]) inv src _ (here_capture sel) ⟨q,hit,within⟩
    rcases anchor with ⟨_,a,mem,lo,hi,under⟩ | ⟨_,bad,_⟩
    · obtain rfl := List.mem_singleton.mp mem
      exact (privconst% ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentLoadOpenOnly
        ProvableZdr.Gate.Proof.QuietRest.ParentWire.Chunk.no_default) prior (src_prefix src cut) on
        (BitVec.eq_of_toNat_eq (Nat.le_antisymm hi lo)) under
    · simp [otherMarkers] at bad

end ProvableZdr.Gate.Proof.QuietRest.ParentWire.Chunk
