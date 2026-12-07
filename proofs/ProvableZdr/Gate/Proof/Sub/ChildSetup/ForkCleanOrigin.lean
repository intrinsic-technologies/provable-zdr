import ProvableZdr.Gate.Proof.Sub.ChildSetup.ForkOutputPipe
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.Entry
import ProvableZdr.Gate.Contracts.CallSetup.ParentVisibility

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs CallSetup Pid1Prov Pid1FdSources Sub.Kept

/-- A recorded pipe2 call is a reply and leaves PID 1 selected at the pipe wrapper's RET. -/
theorem pipeCallTarget {h s w pre e tail c} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (cut : h = pre ++ e :: tail) (seen : e.call = some c) (who : c.tid = pid1) (number : c.nr = 293) :
    Control.selected e.after ∧ e.after.RIP = 0x400117 := by
  obtain ⟨_,prior⟩ := inv_at inv cut
  have earlier := src_at src cut
  rcases Contracts.Attempt.call_cases seen with ⟨a,dec,_⟩ | ⟨a,dec⟩
  · have pending := Contracts.Attempt.call_reply dec seen
    rw [who] at pending
    obtain ⟨call,_,num,_⟩ := pending
    have nr : Engine.syscallNumber call.entry.context = 293 := BitVec.eq_of_toNat_eq (num.symm.trans number)
    obtain ⟨_,which,_,pend,_⟩ := PipeSlots.pending_allocation prior earlier call nr
    obtain ⟨_,after,facts⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.PipeReturn
      ProvableZdr.Gate.Proof.Sub.Pid1FdSources.source_after) inv src cut
    have step := step_at inv cut
    rcases e with ⟨t,d,u,es⟩
    change d = .reply a at dec
    subst d
    obtain ⟨solo,pc,_⟩ := Launch.pipe2_reply_step prior earlier.machine after facts.machine which.fildes_cases pend step
    exact ⟨Launch.selected_of_solo_prep solo,pc⟩
  · obtain ⟨_,_,_,_,found,blocked,num,_⟩ := Contracts.Attempt.call_resume dec seen
    rw [who] at found
    exact ((fdCallsAt prior earlier).notBlocked _ _ _ found blocked (by rw [←num,number]; decide)).elim

/-- Before the entry instruction no parent call has completed. -/
theorem noCallBeforeEntry {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (pc : s.RIP.toNat = 0x400000) :
    ∀ e ∈ h, ∀ c, e.call = some c → c.tid ≠ pid1 := by
  let ctx := ThreadContext.capture s
  have vis : Control.scrubContext s = some ctx := Control.activeContext on.1 on.2
  have path : Unmoved ctx h := by
    rcases lastSet inv src _ vis with unmoved | ⟨pre,e,tail,cut,set,how,_⟩
    · exact unmoved
    · exfalso
      obtain ⟨_,prior⟩ := inv_at inv cut
      have earlier := src_at src cut
      have ran := step_at inv cut
      by_cases own : OwnRun e
      · obtain ⟨j,dec,sel⟩ := own
        exact own_not_entry prior (Kept.parts_of_src earlier) sel (dec ▸ ran) set pc
      · obtain ⟨frame,_⟩ := Census.nonPid1Frame_step Sub.Pid1Stack.handlers prior earlier.machine ran
          (fun j d sel => own ⟨j,d,sel⟩)
        rcases frame.visible _ set with prev | ⟨_,_,v,was,carries,eq⟩
        · exact (how.resolve_left own) prev
        · exact complete_not_entry earlier.machine was carries v (by rw [←eq]; exact pc)
  exact fun e hit c seen => visible_call_other ⟨ctx,(path e hit).1,rfl⟩ seen

/-- At a successful result test the active record has at least the pipe that was just pushed. -/
theorem activeOccupied_at_fall {h s w} (which : Launch.Pipe2Which) (inv : Invariant installed h s w)
    (src : SourceFacts h s) (on : Control.selected s) (pc : s.RIP.toNat = pipeFall which) :
    ∃ i q, (monAt installed h).active = some i ∧ (monAt installed h).attempts[i]? = some q ∧ 0 < q.pipes.size := by
  obtain ⟨g,e,_,a,_,cut,_,_,dec,pend,zero,keep⟩ := pipeReply_at_fall which inv src on pc
  obtain ⟨_,before⟩ := inv_at inv cut
  obtain ⟨_,after,facts⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.PipeReturn
    ProvableZdr.Gate.Proof.Sub.Pid1FdSources.source_after) inv src cut
  have step := step_at inv cut
  rcases e with ⟨t,d,u,es⟩
  change d = .reply a at dec
  subst d
  obtain ⟨_,i,old,q,_,_,ph,row,pushed,_⟩ :=
    successfulAllocation_record which before (src_at src cut) after facts pend step zero
  exact ⟨i,q,(Launch.monAt_starting_invariants inv.endpoint.monitor (keep.session ▸ ph)).2.1,
    keep.attempts ▸ row,by rw [pushed,Array.size_push]; omega⟩

end ProvableZdr.Gate.Proof.Sub.ChildSetup
