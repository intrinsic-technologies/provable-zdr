import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentFrameRegs

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire
open Spec Spec.Gate LinuxUser LinuxUserProofs Sub.Kept Pid1Entries

/-- The anchor that marks the frame owner, and its register-only tail through the write CALL. -/
private def marked (k : Fin 3) : Nat × Nat × Nat × Site :=
  (#v[(0x400d56,0x400d60,0x400d8b,.document), (0x40105c,0x401061,0x40107b,.fail),
    (0x40114b,0x401150,0x40116a,.fail)] : Vector (Nat × Nat × Nat × Site) 3)[k]

private def markerRow (k : Fin 3) : Row where
  anchors := [.at (marked k).1]
  live := [⟨(marked k).2.1,(marked k).2.2.1,[]⟩]

set_option maxRecDepth 65536 in
private theorem closed (k : Fin 3) : (markerRow k).closed = true := by revert k; decide +kernel

private theorem marker_of_pc (k : Fin 3) {s : KernelState} (on : Control.selected s)
    (ip : s.RIP.toNat = (marked k).1) : enterSite s = some (marked k).2.2.2 := by
  have spec : ∀ j : Fin 3, ((marked j).1 = 0x400d56 ∧ (marked j).2.2.2 = .document) ∨
      ((marked j).1 ∈ ReleasePC.failHeaders ∧ (marked j).2.2.2 = .fail) := by decide
  rcases spec k with ⟨pc,site⟩ | ⟨mem,site⟩
  · simp [enterSite,on.1,on.2,ip.trans pc,site,ReleasePC.failHeaders]
  · simp [enterSite,on.1,on.2,ip,mem,site]

private theorem fold_marker (site : Site) (xs : List Edge)
    (ok : ∀ e ∈ xs, ∀ mark, enterSite e.before = some mark → mark = site) :
    xs.foldl (fun acc e => (enterSite e.before).getD acc) site = site := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons]
    have hd : (enterSite x.before).getD site = site := by
      cases eq : enterSite x.before with
      | none => rfl
      | some v => exact ok x List.mem_cons_self v eq
    rw [hd]
    exact ih (fun e he => ok e (List.mem_cons_of_mem _ he))

/-- The last frame marker for each straight-line DOC or FAIL arm fixes its observer site. -/
private theorem frame_marker (k : Fin 3) {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (lo : (marked k).2.1 ≤ s.RIP.toNat) (hi : s.RIP.toNat ≤ (marked k).2.2.1) :
    siteAt h s = (marked k).2.2.2 := by
  let main : Span := ⟨(marked k).2.1,(marked k).2.2.1,[]⟩
  obtain ⟨pre,e,_,rest,_,split,_,_,on,anch,_,_,stay,_⟩ := Row.holds_regs_src _ (closed k)
    (by simp [markerRow]) rfl (by simp [markerRow]) inv src _ (.inl (Control.activeContext sel.1 sel.2))
    ⟨main,List.mem_singleton_self _,lo,hi,List.nil_prefix⟩
  rcases anch with ⟨_,p,mem,l,u,_⟩ | ⟨_,bad,_⟩
  · obtain rfl := List.mem_singleton.mp mem
    have atMark := marker_of_pc k on (Nat.le_antisymm u l)
    have marked_pc : ∀ j : Fin 3, ∀ p ∈ (markerRow j).live ++ (markerRow j).anchors, ∀ n ∈ QuietPid1.sitePCs,
        p.lo ≤ n → n ≤ p.hi → n = (marked j).1 := by decide +kernel
    have clearNow : enterSite s = none := by
      cases eq : enterSite s with
      | none => rfl
      | some t =>
        obtain ⟨_,hit⟩ := QuietPid1.enterSite_some (s := s) (by simp [eq])
        have off := (show ∀ j : Fin 3, ∀ n ∈ QuietPid1.sitePCs,
          ¬ ((marked j).2.1 ≤ n ∧ n ≤ (marked j).2.2.1) by decide) k _ hit
        exact (off ⟨lo,hi⟩).elim
    unfold siteAt
    rw [clearNow,Option.getD_none,split,List.foldl_append,List.foldl_cons,atMark,Option.getD_some]
    apply fold_marker
    intro x hx v mark
    obtain ⟨active,hit⟩ := QuietPid1.enterSite_some (s := x.before) (by simp [mark])
    obtain ⟨a,b,eq⟩ := List.append_of_mem hx
    obtain ⟨p,pm,lo,hi,_⟩ := stay a x b eq _ (.inl (Control.activeContext active.1 active.2))
      (List.all_eq_true.mp QuietPid1.sitePCs_reached _ hit)
    exact Option.some.inj (mark.symm.trans (marker_of_pc k active (marked_pc k p pm _ hit lo hi)))
  · simp [markerRow] at bad

theorem doc_frame_site {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (ip : s.RIP = 0x400d88) : siteAt h s = .document :=
  frame_marker 0 inv src sel (by rw [ip]; decide) (by rw [ip]; decide)

theorem fail_frame_site {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (ip : s.RIP = 0x401074 ∨ s.RIP = 0x401163) : siteAt h s = .fail := by
  rcases ip with pc | pc
  · exact frame_marker 1 inv src sel (by rw [pc]; decide) (by rw [pc]; decide)
  · exact frame_marker 2 inv src sel (by rw [pc]; decide) (by rw [pc]; decide)

end ProvableZdr.Gate.Proof.QuietRest.ParentWire
