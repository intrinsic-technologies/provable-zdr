import ProvableZdr.Gate.Proof.Sub.EmitCuts.CloseEffect

namespace ProvableZdr.Gate.Proof.Sub.EmitCuts.CleanupReturn
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- Expiry leaves the attempt table, peer processes and memory intact. The only
session changes are the phase and the action asking for another truncation. -/
theorem retryEffect {h s w d u es c}
    (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s d = .next u es)
    (issued : Cleanup.IssuedCall h ⟨s,d,u,es⟩ c)
    (packet : Cleanup.RetryExpiry ⟨s,d,u,es⟩)
    (phase : (monAt installed h).session.phase = .retryTruncate)
    (remaining : (monAt installed h).retryRemaining = 1000000000) : CleanupEffect h s d u es c := by
  obtain ⟨t,entry,sleep,sec,ns,time,rfl,found,blocked,off,fits,sample,due,nr,clock,rel,requested⟩ := packet
  let e : Edge := ⟨s,.resume pid1 [.value sec,.value ns],u,es⟩
  obtain ⟨empty,seen,_,_,mon⟩ := Cleanup.pid1_retry_expiry inv found blocked off fits sample due step
    phase nr clock rel (remaining ▸ requested)
  obtain ⟨frame,_,_,tasks,groups⟩ := HandlerWalks.sleep_resume_frame inv mi found blocked
    (by rw [nr]; decide) step
  have peers : HandlerWalks.PeerRows e := ⟨empty,tasks,fun pid _ => groups pid⟩
  obtain ⟨taskDomain, groupDomain⟩ := peers.domains inv.endpoint.pid1Process
  have numbered (k : Nat) (apart : 230 ≠ k) :
      ∀ q, e.call = some q → q.tid = pid1 → q.nr ≠ k := by
    intro q call _
    cases Option.some.inj (seen.symm.trans call)
    exact apart
  have other (tid : Tid) (lt : 1 < tid.val) : tid ≠ pid1 := by
    intro eq
    subst tid
    exact (by decide : ¬ 1 < pid1.val) lt
  refine ⟨?_, ?_, frame.machine.images, frame.machine.backingPages, frame.machine.privateWrites,
    HandlerWalks.lifetime_kept inv.endpoint.refined.lifetime frame.after ?_ taskDomain groupDomain,
    Cleanup.C1.killReturned inv step issued⟩
  · intro _
    rw [mon]
    exact inv.endpoint.memory.sendPending (by rw [phase]; intro receiving; cases receiving)
  · apply Cleanup.C2.attempts_step_of_quiet_syscall inv (by rw [mon])
      (numbered _ (by decide)) (numbered _ (by decide))
      (Successor.sinkRead_none_of_nr (numbered _ (by decide)))
      (fun _ _ => rfl) _ empty (fun tid lt => tasks tid (other tid lt)) (fun tid _ => groups _)
    intro tid lt
    simp [childSelected,Ne.symm (other tid lt)]
  · simp [childAfter, seen]

end ProvableZdr.Gate.Proof.Sub.EmitCuts.CleanupReturn
