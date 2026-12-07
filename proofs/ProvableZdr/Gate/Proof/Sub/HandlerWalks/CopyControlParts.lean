import ProvableZdr.Gate.Proof.Sub.HandlerWalks.ReadReplyStorage
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.ReadRetryStorage
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.WaitRetryStorage
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.WaitReplyStorage
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.SleepStorage
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.SleepResume
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.ReadIterator
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.WaitKinds

namespace ProvableZdr.Gate.Proof.Sub.HandlerWalks
open Spec Spec.Gate LinuxUser LinuxUserProofs Contracts Pid1OpenSites.Launch

/-- The saved scalar read's complete destination fits in the private writable segment. -/
def LaunchReadSpan : Prop :=
  ∀ {h s w t en}, Invariant installed h s w → SavedCall h s t en 0 → ¬Prepare h s →
    ReadSpan (Engine.syscallArguments en.context).arg2.toNat (Engine.syscallArguments en.context).arg3.toNat

theorem copy_layout {h s w d u es c i q} (inv : Invariant installed h s w) (mi : MachineInv s)
    (site : siteAt h s = .launch) (step : Engine.step P s d = .next u es)
    (cs : CallStep h ⟨s,d,u,es⟩ c i q) (post : ¬Prepare h s) (number : c.nr ∈ [0,61,230])
    (notTimer : ¬ TimerRetry ⟨s,d,u,es⟩) (span : LaunchReadSpan) (iterator : LaunchReadWaitIterator)
    (marker : MarkerReadSite) (output : OutputReadSite) (wait : WaitSite) (sleep : SleepSite)
    (stop : Extra.KernelStop h s) (archive : Census.Prov.FrameArchive h) (past : CallSetup.PriorTransfers h)
    (machine : ∀ {h s w}, Invariant installed h s w → MachineInv s) (hidden : ChildStepHiddenParentFrame) :
    Control.ImageLayout (h ++ [⟨s,d,u,es⟩]) u ∧ Control.PrivateBacking u ∧ Control.PrivateWrites u.external := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at number
  rcases Attempt.call_cases cs.call with ⟨a,dec,_⟩ | ⟨a,dec⟩
  · change d = .reply a at dec
    subst d
    rcases number with rd | wt | sl
    · obtain ⟨t,en,saved,args,_⟩ := saved_of_call site cs.call cs.tid
      rw [rd] at saved
      exact read_reply_layout inv mi step cs rd (readSiteFacts inv site cs rd marker output) (args ▸ span inv saved post)
    · exact wait_reply_layout inv mi site step cs.call cs.tid wt wait archive past
    · have storage := sleep_reply_storage inv mi site step cs.call cs.tid sl sleep
      exact ⟨storage.images,storage.backing,storage.privateWrites⟩
  · change d = .resume c.tid a at dec
    rw [cs.tid] at dec
    subst d
    obtain ⟨_,t,en,wait_,row,blocked,nr,args,_⟩ := Attempt.call_resume rfl cs.call
    rcases number with rd | wt | sl
    · have op := nr.symm.trans rd
      obtain ⟨file,rfl⟩ := (iterator inv mi site row blocked (BitVec.eq_of_toNat_eq op)).scalar
      have saved : SavedCall h s t en 0 := ⟨site,row,.inr ⟨_,blocked⟩,op⟩
      exact read_retry_layout inv mi stop step row blocked ((span inv saved post).prefix (Nat.min_le_left _ _))
    · exact wait_retry_layout inv mi stop step row blocked (nr.symm.trans wt) site archive past
    · have op := nr.symm.trans sl
      obtain ⟨timer,rfl⟩ := sleep_retry_reason @machine hidden inv row blocked op
      exact (notTimer ⟨a,t,en,timer,rfl,row,blocked,op⟩).elim

end ProvableZdr.Gate.Proof.Sub.HandlerWalks
