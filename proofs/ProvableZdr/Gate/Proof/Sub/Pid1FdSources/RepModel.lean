import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.RepDispatch
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.SendReplyRow

/-! # The REQ call preserves the absence of the model descriptor up to REP -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources.RepPhase
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup Census Census.Prov
open Sub.Kept Sub.Pid1OpenSites Pid1Entries.State

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

private def replySpans := sendReply.live ++ sendReply.anchors

private theorem open_sites : ∀ r ∈ Coverage.syscallRows, r.2 = 2 →
    ReleasePC.reached r.1 = true ∧ replySpans.all (fun p => !p.has r.1) = true := by decide +kernel

private theorem no_open {h w e} (inv : Invariant installed h e.before w) (src : SourceFacts h e.before)
    (stays : StaysOn replySpans h e.before) : ¬ ModelOpen.ModelOpenTwo e := by
  rintro ⟨c,seen,pid,num,_,_⟩
  rcases Contracts.Attempt.call_cases seen with ⟨a,dec,_⟩ | ⟨a,dec⟩
  · have pending := Contracts.Attempt.call_reply dec seen
    rw [pid] at pending
    obtain ⟨call,_,nr,_,_⟩ := pending
    have row := (complete_row src.machine (Option.get_mem call.present) (.inl (Cleanup.phase_of_pending call)) 0).1
    obtain ⟨reached,outside⟩ := open_sites _ row (nr.symm.trans num)
    obtain ⟨p,mem,pos⟩ := stays _ (here_pending call) reached
    have ex := List.all_eq_true.mp outside _ mem
    simp only [has_of_on pos,Bool.not_true] at ex
    contradiction
  · obtain ⟨_,task,entry,wait,found,blocked,nr,_⟩ := Contracts.Attempt.call_resume dec seen
    rw [pid] at found
    exact (fdCallsAt inv src).notBlocked _ _ _ found blocked (by rw [← nr,num]; decide)

/-- No open wrapper occurs between the selected request dispatch and the REP header. -/
theorem no_model_at_rep_of_agreement (agree : SourceAgreement) (spill : SlotCalls.OutputSpill) {h s w}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (on : Control.selected s)
    (pc : s.RIP.toNat = 0x400eb5) : ¬ ModelOpen.SlotModel (pid1FdLedger h) := by
  have live : ∃ p ∈ sendReply.live, onSpan h (ThreadContext.capture s) p :=
    ⟨⟨0x400e90,0x400fa9,[]⟩,List.mem_cons_self,by change 0x400e90 ≤ s.RIP.toNat; omega,
      by change s.RIP.toNat ≤ 0x400fa9; omega,List.nil_prefix⟩
  obtain ⟨g,e,_,tail,i,cut,prior,dec,active,anchor,_,_,stay,_⟩ :=
    Row.holds_of_regs sendReply sendReply_closed (fun _ m => nomatch m) rfl (fun _ m => nomatch m)
      inv (parts_of_src src) (fun split => parts_of_src (src_at src split)) _ (here_capture on) live
  rcases anchor with ⟨_,p,mem,lo,hi,_⟩ | ⟨_,never,_⟩
  · obtain rfl : p = Span.at 0x400e89 := List.mem_singleton.mp mem
    have ip : e.before.RIP = 0x400e89 := BitVec.eq_of_toNat_eq (Nat.le_antisymm hi lo)
    have start : ¬ ModelOpen.SlotModel (pid1FdLedger (g ++ [e])) := by
      rw [pid1FdLedger_snoc_other (by simp [fdReply,dec])]
      exact no_model_at_request_of_agreement agree spill prior (src_at src cut) active ip
    apply after_anchor (C := fun hist _ => ¬ ModelOpen.SlotModel (pid1FdLedger hist)) inv cut start
    intro pre x post split old held
    have atX : h = (g ++ e :: pre) ++ x :: post := by simp [cut,split]
    obtain ⟨_,ix⟩ := inv_at inv atX
    have sx := src_at src atX
    exact no_open ix sx (stay pre x post split)
      ((ModelOpen.slotModel_step_of_agreement agree ix sx (step_at inv atX) held).resolve_left old)
  · cases never

end ProvableZdr.Gate.Proof.Sub.Pid1FdSources.RepPhase
