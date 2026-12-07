import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.InterleavingSleep
import ProvableZdr.Gate.Proof.Sub.ChildAssembly.WaitSite
import ProvableZdr.Gate.Proof.Machine.Extra.Wait4History

namespace ProvableZdr.Gate.Proof.Sub.PostForkAttempts
open Spec Spec.Gate LinuxUser LinuxUserProofs
open Pid1OpenSites.Launch

private theorem liveChildWait {h s w tid t task entry target addr usage}
    (inv : Invariant installed h s w) (out : outstandingChild h = some tid)
    (has : s.external.task? tid = some t) (found : s.external.task? pid1 = some task)
    (ph : task.phase = .blocked entry (.child target addr usage)) :
    ∃ child, target = .pid child ∧ WaitMatches entry (.child (.pid child) addr usage) := by
  obtain ⟨wa,_,_,_⟩ := inv.sourceFacts.extra.stop.blocked pid1 task entry _ found ph (.inl rfl)
  obtain ⟨_,nr,addrArg,usageArg,_,_,child,_,_,word,kind⟩ := wa
  rcases kind with rfl | rfl
  · have site := (ChildReadEnds.liveChild_header ChildReadEnds.ForkSlot.cleanupNonzeroBranch inv inv.sourceFacts out has).1
    obtain ⟨i,q,id,active,childId,arg,flags⟩ := ChildAssembly.waitSite inv
      ⟨site,found,.inr ⟨_,ph⟩,by rw [nr]; rfl⟩
    have limit := ((inv.endpoint.refined.attempts.processes i q active.2).child id childId).2.1
    have small : id.val < 2^32 := Nat.lt_trans limit (by decide)
    have same : id.val = child.val := by
      rw [arg] at word
      simpa [BitVec.toNat_setWidth,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small,
        Nat.mod_eq_of_lt (Nat.lt_trans small (by decide : 2^32 < 2^64))] using word
    exact ⟨child,rfl,by rw [nr]; rfl,by rw [arg,same],addrArg.symm,flags,usageArg.symm,rfl⟩
  · exact (Extra.KernelStop.pid1NoStaleWait inv task entry addr usage found ph).elim

/-- A resumed parent turn retains the original saved entry and an unreferenced
absolute sleep or exact-PID wait4. -/
theorem interleavingResume {h s w i q tid z} (inv : Invariant installed h s w)
    (active : Active h i q) (child : q.child = some tid)
    (turn : beforeChild (history h) q tid z) {answers} (dec : z.decision = .resume pid1 answers) :
    ∃ entry reason, ResumedWait z entry reason ∧ reason.references = [] ∧
      ((∃ sl, reason = .sleep sl) ∨ ∃ id status usage, reason = .child (.pid id) status usage) := by
  obtain ⟨pre,tail,_,cut,before,out,t,has⟩ := interleavingLive inv active child turn
  have step := (CallSetup.last_segment (e := z) (cut ▸ inv.reached)).1
  rw [dec] at step
  obtain ⟨_,_,task,entry,wait,_,_,found,ph,_⟩ := (KernelFrame.resume before.machineInv step).trace
  have held : task.heldWait = some wait := by simp [Task.heldWait,ph]
  have call : ∃ c, z.call = some c ∧ c.tid = pid1 ∧ c.nr = (Engine.syscallNumber entry.context).toNat ∧
      c.args = Engine.syscallArguments entry.context := by
    simp [Edge.call,dec,found,ph]
  have lt := ((inv.endpoint.refined.attempts.processes i q active.2).child tid child).1
  have other : tid ≠ pid1 := by intro eq; have one : tid.val = 1 := congrArg Tid.val eq; omega
  rcases ChildReadEnds.ForkSlot.pid1ChildWaits before before.sourceFacts other has found ph with
    ⟨sl,rfl⟩ | ⟨tg,addr,usage,rfl⟩
  · exact ⟨entry,.sleep sl,⟨⟨task,found,ph,held⟩,call,liveSleepArgs before out has found ph⟩,rfl,.inl ⟨sl,rfl⟩⟩
  · obtain ⟨id,rfl,match_⟩ := liveChildWait before out has found ph
    exact ⟨entry,.child (.pid id) addr usage,⟨⟨task,found,ph,held⟩,call,match_⟩,rfl,.inr ⟨id,addr,usage,rfl⟩⟩

end ProvableZdr.Gate.Proof.Sub.PostForkAttempts
