import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentBootSite
import ProvableZdr.Gate.Proof.Machine.Quiet.RestGateWire

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire
open Spec Spec.Gate LinuxUser LinuxUserProofs Pid1Entries Sub.Kept

private def cleanupRow : Row where
  anchors := [.at 0x400083, .at 0x40398d]
  live := [
    ⟨0x40008a,0x4000a7,[]⟩,
    ⟨0x4005f0,0x400970,[0x40008a]⟩,
    ⟨0x400047,0x400082,[0x40008f]⟩,
    ⟨0x400280,0x400297,[0x400623,0x40008a]⟩,
    ⟨0x400260,0x400272,[0x400643,0x40008a]⟩,
    ⟨0x400220,0x400234,[0x4006a7,0x40008a]⟩,
    ⟨0x400220,0x400234,[0x4006f7,0x40008a]⟩,
    ⟨0x4003d0,0x4003e8,[0x4008c9,0x40008a]⟩,
    ⟨0x400220,0x400234,[0x4008d6,0x40008a]⟩,
    ⟨0x4003d0,0x4003e8,[0x400900,0x40008a]⟩,
    ⟨0x400330,0x40034b,[0x400951,0x40008a]⟩,
    ⟨0x40008a,0x40008a,[]⟩,
    ⟨0x4005f0,0x4007e2,[]⟩,
    ⟨0x400280,0x400297,[0x400623]⟩,
    ⟨0x400260,0x400272,[0x400643]⟩,
    ⟨0x400220,0x400234,[0x4006a7]⟩,
    ⟨0x400220,0x400234,[0x4006f7]⟩,
    ⟨0x403994,0x4039a1,[]⟩,
    ⟨0x400280,0x400297,[0x40399c]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem closed : cleanupRow.closed = true := by kept_closed cleanupRow

def cleanupScalar (n : Nat) : Bool :=
  cleanupRow.live.any fun p => p.chain.isEmpty && decide (p.lo ≤ n ∧ n ≤ p.hi)

private theorem fold_cleanup (l : List Edge)
    (marks : ∀ x ∈ l, ∀ site, enterSite x.before = some site → site = .cleanup) :
    l.foldl (fun site e => (enterSite e.before).getD site) .cleanup = .cleanup := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have start : (enterSite x.before).getD .cleanup = .cleanup := by
      cases eq : enterSite x.before with
      | none => rfl
      | some site => exact marks x List.mem_cons_self _ eq
    rw [List.foldl_cons,start]
    exact ih fun e mem => marks e (List.mem_cons_of_mem _ mem)

private theorem cleanup_mark {t : KernelState} (on : Control.selected t)
    (pc : t.RIP.toNat ∈ [0x400083,0x40398d]) : enterSite t = some .cleanup := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at pc
  rcases pc with pc | pc <;> simp [enterSite, on.1, on.2, pc, ReleasePC.failHeaders]

/-- Every active store in a cleanup span sees the cleanup site, including the overflow kill path. -/
theorem cleanup_scalar_site {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : cleanupScalar s.RIP.toNat = true) : siteAt h s = .cleanup := by
  obtain ⟨p,mem,ok⟩ := List.any_eq_true.mp pc
  obtain ⟨nil,bounds⟩ := (Bool.and_eq_true _ _).mp ok
  obtain ⟨lo,hi⟩ := of_decide_eq_true bounds
  have here : onSpan h (Machine.ThreadContext.capture s) p :=
    ⟨lo,hi,by rw [List.isEmpty_iff.mp nil]; exact List.nil_prefix⟩
  have mark {t : KernelState} {r : Span} (pm : r ∈ cleanupRow.live ++ cleanupRow.anchors)
      (lo : r.lo ≤ t.RIP.toNat) (hi : t.RIP.toNat ≤ r.hi) {v} (tag : enterSite t = some v) :
      v = .cleanup := by
    obtain ⟨on,hit⟩ := QuietPid1.enterSite_some (s := t) (by simp [tag])
    have allowed : ∀ r ∈ cleanupRow.live ++ cleanupRow.anchors, ∀ n ∈ QuietPid1.sitePCs,
        r.lo ≤ n → n ≤ r.hi → n ∈ [0x400083,0x40398d] := by decide +kernel
    exact Option.some.inj (tag.symm.trans (cleanup_mark on (allowed _ pm _ hit lo hi)))
  obtain ⟨pre,e,_,rest,_,split,_,_,on,anch,_,_,stay,_⟩ :=
    Row.holds_regs_src cleanupRow closed (by simp [cleanupRow]) rfl (by simp [cleanupRow])
      inv src _ (.inl (Control.activeContext sel.1 sel.2)) ⟨p,mem,here⟩
  rcases anch with ⟨_,q,qm,ql,qh,_⟩ | ⟨_,bad,_⟩
  · have initialPC : e.before.RIP.toNat ∈ [0x400083,0x40398d] := by
      simp only [cleanupRow,List.mem_cons,List.not_mem_nil,or_false] at qm
      rcases qm with rfl | rfl <;> exact (Nat.le_antisymm qh ql) ▸ (by decide)
    have initial := cleanup_mark on initialPC
    have restMark : ∀ x ∈ rest, ∀ v, enterSite x.before = some v → v = .cleanup := by
      intro x xm v tag
      obtain ⟨a,b,cut⟩ := List.append_of_mem xm
      obtain ⟨active,hit⟩ := QuietPid1.enterSite_some (s := x.before) (by simp [tag])
      obtain ⟨q,qm,ql,qh,_⟩ := stay a x b cut _ (.inl (Control.activeContext active.1 active.2))
        (List.all_eq_true.mp QuietPid1.sitePCs_reached _ hit)
      exact mark qm ql qh tag
    unfold siteAt
    rw [split,List.foldl_append,List.foldl_cons,initial,Option.getD_some,fold_cleanup _ restMark]
    cases tag : enterSite s with
    | none => rfl
    | some v => exact mark (List.mem_append_left _ mem) lo hi tag
  · simp [cleanupRow] at bad

/-- A run outside the wire cannot replace a cleanup site with a key-retaining site. -/
theorem cleanup_scalar_wire {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (on : Control.selected u) (outside : outsideWire u.RIP.toNat)
    (pc : cleanupScalar s.RIP.toNat = true) :
    WireRefinement installed (h ++ [⟨s,.run i,u,es⟩]) u w := by
  apply wire_inactive on outside
  rintro ⟨keyed,_⟩
  cases entered : enterSite u with
  | none =>
    rw [siteAt_snoc_none (e := ⟨s,.run i,u,es⟩) entered, cleanup_scalar_site inv src sel pc] at keyed
    exact absurd keyed (by decide)
  | some site =>
    simp only [outsideWire,Bool.and_eq_true,Bool.not_eq_true',List.contains_eq_mem,
      decide_eq_false_iff_not,Bool.and_eq_false_imp,decide_eq_true_eq] at outside
    exact (privconst% ProvableZdr.Gate.Proof.Machine.Quiet.RestForkWire
      ProvableZdr.Gate.Proof.QuietRest.key_entry) outside.2 entered
        (by simpa only [siteAt,entered,Option.getD_some] using keyed)

end ProvableZdr.Gate.Proof.QuietRest.ParentWire
