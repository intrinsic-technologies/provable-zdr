import ProvableZdr.Gate.Proof.Sub.SealSite.DeadlineCopyHistory
import ProvableZdr.Gate.Proof.Sub.SealSite.PlainHeader
import ProvableZdr.Gate.Proof.Sub.SealSite.PlainTail
import ProvableZdr.Gate.Proof.Sub.SealSite.PlainNoChild

namespace ProvableZdr.Gate.Proof.Sub.SealSite
open Spec Spec.Gate LinuxUser LinuxUser.Machine Sub.Kept Plain

private abbrev Waiting (h : List Edge) := ∃ keys i due f, Plain.W keys i due f (monAt installed h)

def WaitingAtChildHeader : Prop := ∀ {h s w}, Invariant installed h s w → Control.selected s →
  s.RIP = 0x405cf0 → Waiting h

private def cleanupWait : Row where
  anchors := [.at 0x403a61,.at 0x405cf0]
  live := [⟨0x405cf9,0x405d3c,[]⟩,⟨0x405d48,0x405d66,[]⟩] ++ F1.live

set_option maxRecDepth 100000 in
private theorem cleanupWait_closed : cleanupWait.closed = true := by decide +kernel

private def afterCleanup : Row where
  anchors := F2.anchors
  live := F2.live

set_option maxRecDepth 100000 in
private theorem afterCleanup_holds : RowHolds afterCleanup := fun inv =>
  Row.holds_regs afterCleanup (by decide +kernel) (by simp [afterCleanup]) rfl (by simp [afterCleanup]) inv

set_option maxRecDepth 100000 in
private theorem killedCleanup_holds : RowHolds K := fun inv =>
  Row.holds_regs K (by decide +kernel) (by simp [K]) rfl (by simp [K]) inv

private theorem waitingAlongRow {r : Row} (holds : RowHolds r) (returns : r.returns = [])
    (quiet : quietSpans (r.live ++ r.anchors) = true)
    (fromAnchor : ∀ {h s w}, Invariant installed h s w → Control.selected s →
      ∀ p ∈ r.anchors, onSpan h (ThreadContext.capture s) p → Waiting h)
    {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (live : ∃ p ∈ r.live, onSpan h (ThreadContext.capture s) p) : Waiting h := by
  have since := holds inv _ (here_capture sel) live
  obtain ⟨_,_,_,_,_,_,_,before,on,⟨p,mem,atPos⟩,_,_,carry,_⟩ :=
    since_frame reached_machineInv returns quiet inv since
  obtain ⟨keys,i,due,f,wait⟩ := fromAnchor before on p mem atPos
  exact ⟨keys,i,due,f,carry (waiting_run wait)⟩

private theorem waitingInCleanup (absent : Plain.NoChildPhase) (child : WaitingAtChildHeader)
    {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (live : ∃ p ∈ F1.live, onSpan h (ThreadContext.capture s) p) : Waiting h := by
  have holds : RowHolds cleanupWait := fun inv => Row.holds_regs cleanupWait cleanupWait_closed
    (by simp [cleanupWait]) rfl (by simp [cleanupWait]) inv
  apply waitingAlongRow holds rfl (by decide +kernel) _ inv sel
  · obtain ⟨p,mem,on⟩ := live
    exact ⟨p,List.mem_append_right _ mem,on⟩
  · intro h s w before on p member atPos
    change p ∈ [Span.at 0x403a61,Span.at 0x405cf0] at member
    rcases List.mem_cons.mp member with rfl | other
    · obtain ⟨keys,i,due,f,phase,_⟩ := absent before on (BitVec.eq_of_toNat_eq (rip_of_on atPos).1)
      exact ⟨keys,i,due,f,phase⟩
    · cases List.mem_singleton.mp other
      exact child before on (BitVec.eq_of_toNat_eq (rip_of_on atPos).1)

private theorem cleanupKillExcluded (absent : Plain.NoChildPhase) (child : WaitingAtChildHeader)
    {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    {p : Span} (mem : p ∈ K.anchors) (on : onSpan h (ThreadContext.capture s) p) : False := by
  obtain ⟨lo,hi,chain⟩ := on
  change p.lo ≤ s.RIP.toNat at lo
  change s.RIP.toNat ≤ p.hi at hi
  simp only [K,List.mem_cons,List.not_mem_nil,or_false] at mem
  have pc : s.RIP.toNat = 0x40041a := by rcases mem with rfl | rfl <;> exact Nat.le_antisymm hi lo
  have live : ∃ q ∈ F1.live, onSpan h (ThreadContext.capture s) q := by
    rcases mem with rfl | rfl
    · exact ⟨⟨0x400400,0x40041a,[0x403a64]⟩,by decide,by change 0x400400 ≤ s.RIP.toNat; omega,hi,chain⟩
    · exact ⟨⟨0x400400,0x40041a,[0x405d69]⟩,by decide,by change 0x400400 ≤ s.RIP.toNat; omega,hi,chain⟩
  obtain ⟨_,_,_,_,wait⟩ := waitingInCleanup absent child inv sel live
  exact no_kill_while_waiting inv wait sel (by rw [pc]; decide)

theorem waitingAtDeadlineStore (absent : Plain.NoChildPhase) (child : WaitingAtChildHeader)
    {h s w} (inv : Invariant installed h s w) (sel : Control.selected s) (pc : s.RIP = 0x403a88) :
    Waiting h := by
  apply waitingAlongRow afterCleanup_holds rfl F2_quiet _ inv sel
  · exact ⟨⟨0x403a69,0x403af3,[]⟩,by decide,by change _ ≤ s.RIP.toNat; rw [pc]; decide,
      by change s.RIP.toNat ≤ _; rw [pc]; decide,List.nil_prefix⟩
  · intro h s w before active p member pos
    obtain ⟨lo,hi,chain⟩ := pos
    change p.lo ≤ s.RIP.toNat at lo
    change s.RIP.toNat ≤ p.hi at hi
    have skipped (caller) (at_ : p = Span.at 0x40045d [caller])
        (listed : Span.at 0x40045d [caller] ∈ F1.live) : Waiting h := by
      subst p
      exact waitingInCleanup absent child before active ⟨_,listed,lo,hi,chain⟩
    have killed (caller) (at_ : p = Span.at 0x40045b [caller])
        (listed : (⟨0x40044b,0x40045b,[caller]⟩ : Span) ∈ K.live) : Waiting h := by
      subst p
      have ip : 0x40045b ≤ s.RIP.toNat := lo
      obtain ⟨_,_,_,_,_,_,arch,_,selected,anc,_⟩ := killedCleanup_holds before _ (here_capture active)
        ⟨_,listed,by change 0x40044b ≤ s.RIP.toNat; omega,hi,chain⟩
      obtain ⟨q,listedq,atq⟩ := anchored_plain rfl anc
      exact (cleanupKillExcluded absent child arch selected listedq atq).elim
    simp only [afterCleanup,F2,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · exact skipped _ rfl (by decide)
    · exact killed _ rfl (by decide)
    · exact skipped _ rfl (by decide)
    · exact killed _ rfl (by decide)

theorem waitingAtCopy_of_child (apart : PhaseSaveApart) (absent : Plain.NoChildPhase)
    (child : WaitingAtChildHeader) : Sub.ReplySite.WaitingAtCopy := by
  intro h s w inv sel pc site
  obtain ⟨pre,e,rest,_,_,split,before,on,ip,_,_,retries⟩ := deadlineCopyOrigin_of_kept apart inv sel pc site
  obtain ⟨k,i,r,f,wait⟩ := waitingAtDeadlineStore absent child before on ip
  refine ⟨k,i,r,f,?_⟩
  rw [split]
  exact retry_stretch (e :: rest) wait (fun y m c seen who => (retries y m c seen who).elim) (by rw [← split]; exact inv.endpoint.monitor)

end ProvableZdr.Gate.Proof.Sub.SealSite
