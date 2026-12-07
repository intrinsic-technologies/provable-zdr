import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.ForkLifetime
import ProvableZdr.Gate.Proof.Pid1Prov.ForkSampleHistory
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.NoChild.Seal
import ProvableZdr.Gate.Contracts.Launch.Setup

namespace ProvableZdr.Gate.Proof.Sub.PostForkAttempts
open Spec Spec.Gate LinuxUser
open Pid1OpenSites.Launch Pid1Prov

/-- The preceding clock sampled this attempt. A recorded preparation error would have
sent it to cleanup or to the reply deadline instead of the fork phase. -/
theorem forkSetupPassed {h s w i q keys j kill reply} (inv : Invariant installed h s w)
    (src : SourceFacts h s) {ref : KernelData.PendingSyscall s.external pid1}
    (pending : s.external.pendingSyscall? pid1 = some ref) (nr : Engine.syscallNumber ref.entry.context = 57)
    (active : Active h i q) (forking : (monAt installed h).session.phase = .forking keys j kill reply) :
    q.setupFailed = false := by
  obtain ⟨pre,r,mid,origin,tail,val,cut,⟨front,push,body,split,on,ip,_,quiet⟩,seen,_,_,_,sample,later⟩ :=
    preparedClockSample_at_pendingFork inv src pending nr
  have cutPush : h = front ++ push :: (body ++ r :: (mid ++ origin :: tail)) := by simp [cut,split]
  obtain ⟨⟨_,atPush⟩,facts,_⟩ :=
    (privconst% ProvableZdr.Gate.Proof.Pid1Prov.PrepPipeFlag ProvableZdr.Gate.Proof.Pid1Prov.prefixInputs)
      inv src (preparationHistory_of_source inv src) cutPush
  obtain ⟨k,id,starting,ready⟩ := (prepClockEntry_of_source atPush facts on ip).starting
  obtain ⟨v,archive⟩ := inv.prefix pre.length r (by simp [cut])
  have prior : Invariant installed pre r.before v := by simpa [cut] using archive
  obtain ⟨ss,arr,_⟩ := quietMonitor (split ▸ prior.endpoint.monitor) quiet
  rw [← split] at ss arr
  have phase := ss ▸ starting
  obtain ⟨_,act,old,oldAt,_⟩ := Proof.Launch.monAt_starting_invariants prior.endpoint.monitor phase
  obtain ⟨saved,ans,decision,_,arg,ptr,empty,clock,ns⟩ := seen
  have shape : r = ⟨r.before,.reply ans,r.after,[]⟩ := by cases r; simp_all
  have observed : (Edge.mk r.before (.reply ans) r.after []).call =
      some ⟨pid1,228,Engine.syscallArguments saved.entry.context,some 0⟩ := shape ▸ clock
  obtain ⟨_,kept,_,_,_,outcome⟩ := (privconst% ProvableZdr.Gate.Contracts.Launch.DeadlinesSite
    ProvableZdr.Gate.Proof.Launch.clock_observe_eq) (v := 0) prior (call := saved)
      observed arg ns phase act oldAt (ready old (arr ▸ oldAt))
  rw [← shape] at kept outcome
  have suffix : h = (pre ++ [r]) ++ (mid ++ origin :: tail) := by simpa using cut
  obtain ⟨session,rows,same⟩ := quietMonitor (suffix ▸ inv.endpoint.monitor) later
  rw [← suffix] at session rows same
  have sameId := Option.some.inj (active.1.symm.trans (same.trans kept))
  subst id
  rw [session] at forking
  rcases outcome with ⟨noTime,_⟩ | ⟨t,read,fail | ⟨_,next,edit⟩⟩
  · rw [ptr,sample] at noTime; contradiction
  · exact (fail.1 rfl).elim
  rw [ptr,sample] at read
  cases Option.some.inj read
  have found := active.2
  rw [rows,edit,Array.getElem?_modify] at found
  simp only [ite_true,oldAt,Option.map_some,Option.some.injEq] at found
  subst q
  change old.setupFailed = false
  cases good : old.setupFailed with
  | false => rfl
  | true =>
    rw [next] at forking
    simp only [good,↓reduceIte] at forking
    cases times : requestDeadlines val (monAt installed pre).session.lifetimeMs with
    | none =>
      rw [overflow_before_fork _ _ _ _ phase times _ (.inr rfl)] at forking
      cases forking
    | some pair =>
      obtain ⟨ka,ra⟩ := pair
      obtain ⟨frame,sealed⟩ := Pid1OpenSites.NoChild.sealRep_of_serving (h := pre) (by rw [phase]; rfl)
      rw [prepared_failure_before_release _ _ _ _ _ _ _ phase times sealed] at forking
      cases forking

end ProvableZdr.Gate.Proof.Sub.PostForkAttempts
