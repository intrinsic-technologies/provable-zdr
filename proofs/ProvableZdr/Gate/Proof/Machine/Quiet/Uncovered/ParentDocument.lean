import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentAttestArms
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentSendHistory
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.SendDocRow

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire
open Spec Spec.Gate LinuxUser LinuxUserPrelude CallSetup Pid1Entries Sub.Kept
open Pid1Entries.State (sendDoc sendDoc_closed)
open Sub.AttestIoctl.Doc (armsRow)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem doc_spans : ∀ p ∈ sendDoc.live ++ sendDoc.anchors, ∀ n ∈ QuietPid1.sitePCs,
    ¬ (p.lo ≤ n ∧ n ≤ p.hi) ∨ n = 0x400d32 ∨ n = 0x400d56 ∨
      (n = 0x40398d ∧ Attest.chain <+: p.chain) ∨
      ∃ r ∈ armsRow.live, r.lo ≤ n ∧ n ≤ r.hi ∧ r.chain <+: p.chain := by decide +kernel

private theorem doc_marker {h s w site} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (mark : enterSite s = some site)
    (pos : ∃ p ∈ sendDoc.live ++ sendDoc.anchors, onSpan h (Machine.ThreadContext.capture s) p) :
    site ∈ Successor.keySites := by
  obtain ⟨sel,hit⟩ := QuietPid1.enterSite_some (s := s) (by simp [mark])
  obtain ⟨p,pm,lo,hi,chain⟩ := pos
  rcases doc_spans _ pm _ hit with off | pc | pc | ⟨pc,under⟩ | ⟨r,rm,l,u,under⟩
  · exact (off ⟨lo,hi⟩).elim
  · have eq : enterSite s = some .attest := by simp [enterSite,sel.1,sel.2,pc,ReleasePC.failHeaders]
    cases eq.symm.trans mark
    decide
  · have eq : enterSite s = some .document := by simp [enterSite,sel.1,sel.2,pc,ReleasePC.failHeaders]
    cases eq.symm.trans mark
    decide
  · exact (Attest.overflow_never inv (parts_of_src src) (past_of_src src) _
      (.inl (Control.activeContext sel.1 sel.2)) ⟨Nat.le_of_eq pc.symm,Nat.le_of_eq pc,under.trans chain⟩).elim
  · exact (Attest.arms_row_never inv (parts_of_src src) (past_of_src src)
      (.inl (Control.activeContext sel.1 sel.2)) ⟨r,rm,l,u,under.trans chain⟩).elim

private theorem fold_keys (l : List Edge) {site : Site} (start : site ∈ Successor.keySites)
    (markers : ∀ e ∈ l, ∀ v, enterSite e.before = some v → v ∈ Successor.keySites) :
    l.foldl (fun acc e => (enterSite e.before).getD acc) site ∈ Successor.keySites := by
  induction l generalizing site with
  | nil => exact start
  | cons e l ih =>
    apply ih
    · change (enterSite e.before).getD site ∈ Successor.keySites
      cases eq : enterSite e.before with
      | none => exact start
      | some v => exact markers e List.mem_cons_self v eq
    · exact fun x hx => markers x (List.mem_cons_of_mem _ hx)

private theorem doc_owner {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP.toNat = 0x400d50) : siteAt h s ∈ Successor.keySites := by
  let main : Span := ⟨0x400d28,0x400d93,[]⟩
  have pos : onSpan h (Machine.ThreadContext.capture s) main :=
    ⟨by change 0x400d28 ≤ s.RIP.toNat; omega,by change s.RIP.toNat ≤ 0x400d93; omega,List.nil_prefix⟩
  obtain ⟨pre,e,v,rest,i,split,inv0,dec,active,anch,_,_,stay,_⟩ :=
    Row.holds_regs_src _ sendDoc_closed (by simp [sendDoc]) rfl (by simp [sendDoc]) inv src _
      (.inl (Control.activeContext sel.1 sel.2)) ⟨main,by decide,pos⟩
  rcases anch with ⟨_,p,pm,lo,hi,_⟩ | ⟨_,bad,_⟩
  · obtain rfl := List.mem_singleton.mp pm
    have ip : e.before.RIP.toNat = 0x400d21 := Nat.le_antisymm hi lo
    have vis := (read_trace inv0 (src_prefix src split)).2.1.visible _ (Control.activeContext active.1 active.2)
    change Vis e.before.RIP.toNat pre e.before _ at vis
    rw [ip] at vis
    obtain ⟨_,_,_,trail,_⟩ := vis
    have start : siteAt pre e.before ∈ Successor.keySites := by rw [trail.site]; decide
    have clear : enterSite s = none := by simp [enterSite,sel.1,sel.2,pc,ReleasePC.failHeaders]
    unfold siteAt at start ⊢
    rw [clear, Option.getD_none,split,List.foldl_append,List.foldl_cons]
    apply fold_keys _ start
    intro x mem site mark
    obtain ⟨a,b,cut⟩ := List.append_of_mem mem
    have full : h = ((pre ++ [e]) ++ a) ++ x :: b := by simp [split,cut]
    obtain ⟨v,snap⟩ := inv.prefix ((pre ++ [e]) ++ a).length x (by rw [full]; simp)
    rw [full,List.take_left] at snap
    apply doc_marker snap (src_prefix src full) mark
    have ⟨on,hit⟩ := QuietPid1.enterSite_some (s := x.before) (by simp [mark])
    simpa [List.append_assoc] using stay a x b cut _ (.inl (Control.activeContext on.1 on.2))
      (List.all_eq_true.mp QuietPid1.sitePCs_reached _ hit)
  · simp [sendDoc] at bad

set_option maxRecDepth 65536 in
/-- The successful attestation return reaches DOC with its archived scalar intact. -/
theorem document_entry {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (hist : h ≠ []) (sel : Control.selected s) (run : Engine.step P s (.run i) = .next u es)
    (quiet : NoEmission h s (.run i) u es) (on : Control.selected u) (pc : u.RIP = 0x400d56) :
    WireRefinement installed (h ++ [⟨s,.run i,u,es⟩]) u w := by
  have fromPC := gate_sources [0x400d50] [0x400d56] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) inv src sel run on (by rw [pc]; decide)
  have ip : s.RIP.toNat = 0x400d50 := List.mem_singleton.mp fromPC
  have rip : s.RIP = 0x400d50 := BitVec.eq_of_toNat_eq ip
  have ext := (Receive.jumpForm_step_exact (.jcc32 8 0xfffffc50) inv.endpoint.refined.machine sel
    (by rw [rip]; decide) (by rw [rip]; decide) (by rw [rip]; decide +kernel) run).2.1
  apply mark_only on (by rw [pc]; decide)
  exact fun _ => attested_of_run inv hist quiet (fun _ => doc_owner inv src sel ip) (by simp only [memory,ext])

end ProvableZdr.Gate.Proof.QuietRest.ParentWire
