import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.KillWaitRows
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.KillCollect
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.KillSlotFrame

namespace ProvableZdr.Gate.Proof.QuietRest.ParentKill
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs
open CallSetup Census Census.Prov Sub.Kept Sub.Pid1FdSources Sub.MTruncate

set_option maxRecDepth 2048

private theorem at_clear {pre x} (anch : beforeWait.Anchored pre x) : x.before.RIP ∈ clearPCs := by
  rcases anch with ⟨_,p,mem,lo,hi,_⟩ | ⟨_,bad,_⟩
  · have listed : ∀ p ∈ beforeWait.anchors, p.lo = p.hi ∧ BitVec.ofNat 64 p.lo ∈ clearPCs := by decide
    obtain ⟨eq,hit⟩ := listed _ mem
    have loc : x.before.RIP.toNat = p.lo := Nat.le_antisymm (Nat.le_trans hi (Nat.le_of_eq eq.symm)) lo
    rw [←loc, BitVec.ofNat_toNat] at hit
    exact hit
  · cases bad

private theorem zero_after_clear {h w w' i} {x : Edge} (prior : Invariant installed h x.before w)
    (facts : SourceFacts h x.before) (after : Invariant installed (h ++ [x]) x.after w')
    (on : Control.selected x.before) (atClear : x.before.RIP ∈ clearPCs) (dec : x.decision = .run i)
    (step : Engine.step P x.before x.decision = .next x.after x.events) : SlotZero x.after := by
  obtain ⟨s,d,u,es⟩ := x
  change d = .run i at dec
  subst d
  exact clear_slot prior facts after.endpoint.refined.machine on atClear step

/-- Every pending or blocked PID-1 wait4 is downstream of one of the four full-word clears.
The bytes survive until and including the accepted edge on which the call completes. -/
theorem wait_slot_zero {h w} {e : Edge} {c : Call} (inv : Invariant installed h e.before w)
    (src : SourceFacts h e.before) (step : Engine.step P e.before e.decision = .next e.after e.events)
    (called : e.call = some c) (pid : c.tid = pid1) (nr : c.nr = 61) : SlotZero e.after := by
  obtain ⟨ctx,here,measured⟩ := saved_pc src.machine called pid
  have pc : ctx.RIP.toNat = 0x400270 :=
    (show ∀ r ∈ Coverage.syscallRows, r.2 = 61 → r.1 = 0x400270 by decide) _ measured nr
  obtain ⟨pre,x,_,rest,i,split,prior,dec,on,anch,_,_,stays,avoid⟩ :=
    beforeWait.holds_regs_src beforeWaitClosed (by simp [beforeWait]) rfl (by simp [beforeWait]) inv src ctx here
      ⟨⟨0x400260,0x400270,[]⟩,by decide,by change _ ≤ ctx.RIP.toNat; rw [pc]; decide,
        by change ctx.RIP.toNat ≤ _; rw [pc]; decide,List.nil_prefix⟩
  obtain ⟨_,after⟩ := PhaseSrc.after_inv inv split
  have zero := zero_after_clear prior (src_at src split) after on (at_clear anch) dec (step_at inv split)
  have before : SlotZero e.before := since_bytes inv src split zero (by
    intro y mem j run sel writer
    obtain ⟨g,tail,eq⟩ := List.append_of_mem mem
    have reached := List.all_eq_true.mp writerReached
    obtain ⟨span,listed,pos⟩ := stays g y tail eq _ (here_capture sel) (reached _ writer)
    rcases List.mem_append.mp listed with live | anchor
    · have excluded := List.all_eq_true.mp (List.all_eq_true.mp waitInterior _ live) _ writer
      have inside : span.has y.before.RIP.toNat = true := Span.has_iff.mpr ⟨pos.1,pos.2.1⟩
      exact Bool.noConfusion ((congrArg Bool.not inside).symm.trans excluded)
    · exact avoid g y tail j eq run sel (.inl ⟨reached _ writer,span,anchor,pos⟩))
  have notRun : ∀ i, e.decision ≠ .run i := by
    intro i d
    simp [Edge.call,d] at called
  exact fun j lt => (slot_frame inv src step (fun i run _ => (notRun i run).elim) j lt).trans (before j lt)

end ProvableZdr.Gate.Proof.QuietRest.ParentKill
