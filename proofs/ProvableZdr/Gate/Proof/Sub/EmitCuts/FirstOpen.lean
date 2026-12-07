import ProvableZdr.Gate.Proof.Sub.EmitCuts.FirstOpenRow
import ProvableZdr.Gate.Proof.Sub.EmitCuts.LoopWindow
import ProvableZdr.Gate.Proof.Sub.MTruncate.SlotAnchors

namespace ProvableZdr.Gate.Proof.Sub.EmitCuts.TruncateLoop
open Spec Spec.Gate LinuxUser LinuxUser.Machine Kept Census Contracts.Attempt

/-- The startup row has no completed truncating open. A pending first open is
in the row, but its return instruction is outside the row. -/
theorem first_open_fresh {h s w ctx} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (here : Here s ctx) (inside : ∃ p ∈ beforeFirst.live, onSpan h ctx p) :
    ∀ x ∈ h, ¬ TruncGuard.TruncEdge x := by
  obtain ⟨g,a,_,rest,i,split,prior,dec,sel,anchor,_,_,stay,_⟩ :=
    Row.holds_regs_src _ beforeFirst_closed (by simp [beforeFirst]) rfl (by simp [beforeFirst])
      inv src ctx here inside
  have start : a.before.RIP = 0x400000 := by
    rcases anchor with ⟨_,p,member,lo,hi,_⟩ | ⟨p,member,_⟩
    · cases List.mem_singleton.mp member
      exact BitVec.eq_of_toNat_eq (Nat.le_antisymm hi lo)
    · simp [beforeFirst] at member
  intro x mem edge
  obtain ⟨c,n,seen,who,res,_,_⟩ := id edge
  rw [split,List.mem_append,List.mem_cons] at mem
  rcases mem with old | rfl | late
  · exact MTruncate.entry_quiet_at prior (src_prefix src split) (Control.activeContext sel.1 sel.2)
      start x old c seen who
  · rcases call_cases seen with ⟨_,dec',_⟩ | ⟨_,dec'⟩ <;> rw [dec] at dec' <;> cases dec'
  · obtain ⟨pre,post,mid⟩ := List.append_of_mem late
    have whole : h = (g ++ a :: pre) ++ x :: post := by simp [split,mid]
    obtain ⟨_,atX⟩ := inv_split inv whole
    have facts := src_prefix src whole
    obtain ⟨before,after,shown,vis,_,_,next⟩ :=
      completed_positions atX facts (PhaseSrc.reached_link inv.reached whole).2.2 seen who res
    obtain ⟨ctx',other,ip⟩ := truncation_position facts edge
    rw [shown.unique other,ip] at next
    have pc : after.RIP.toNat = 0x4003e8 := next
    have on := after_in_window inv here inside split stay mid (.inl vis) (by rw [pc]; decide +kernel)
    exact not_on_of_all (pc := 0x4003e8) (L := beforeFirst.live ++ beforeFirst.anchors)
      (by decide +kernel) pc on

theorem first_open_phase {h s w ctx} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (here : Here s ctx) (pc : ctx.RIP.toNat = 0x4003e6) (stack : [0x4008c9] <+: callSites h) :
    (monAt installed h).session.phase ≠ .retryTruncate ∧
      (monAt installed h).session.phase ≠ .paused := by
  exact fresh_phase (first_open_fresh inv src here ⟨⟨0x4003d0,0x4003e6,[0x4008c9]⟩,
    by decide,by change 0x4003d0 ≤ _; omega,by change _ ≤ 0x4003e6; omega,stack⟩)

end ProvableZdr.Gate.Proof.Sub.EmitCuts.TruncateLoop
