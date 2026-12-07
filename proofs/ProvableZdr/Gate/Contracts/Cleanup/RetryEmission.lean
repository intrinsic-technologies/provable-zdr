import ProvableZdr.Gate.Contracts.Cleanup.RetryHistory

namespace ProvableZdr.Gate.Proof.Cleanup
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- The retry wake changes the session and issues a truncation action even
though the accepted resume produces no events. Its wire cursor stays put. -/
theorem retry_expiry_effect {h s w u answers es} (inv : Invariant installed h s w)
    (step : Engine.step P s (.resume pid1 answers) = .next u es)
    (packet : RetryExpiry ⟨s,.resume pid1 answers,u,es⟩)
    (phase : (monAt installed h).session.phase = .retryTruncate)
    (remaining : (monAt installed h).retryRemaining = 1000000000)
    (facts : EdgeFacts installed ⟨s,.resume pid1 answers,u,es⟩)
    (memory : MachineCuts installed (h ++ [⟨s,.resume pid1 answers,u,es⟩]) u w)
    (refined : Refinement installed (h ++ [⟨s,.resume pid1 answers,u,es⟩]) u w)
    (process : Pid1ProcessFacts u.external) (noKvm : VM.NoKvm u.external)
    (pipes : OverflowSeen h → NoGatePipes u) :
    let e := Edge.mk s (.resume pid1 answers) u es
    Effect installed h w e w ∧ planned installed (h ++ [e]) w = planned installed h w ∧
      (installed.nsm.observe e).1 = [] ∧
      (monAt installed (h ++ [e])).session ≠ (monAt installed h).session := by
  obtain ⟨task,entry,sleep,sec,ns,time,decision,found,blocked,off,fits,sample,due,nr,clock,rel,requested⟩ := packet
  cases decision
  let e := Edge.mk s (.resume pid1 [.value sec,.value ns]) u es
  obtain ⟨empty,call,trace,quiet,mon⟩ := pid1_retry_expiry inv found blocked off fits sample due step phase
    nr clock rel (remaining ▸ requested)
  have prior : OverflowSeen (h ++ [e]) → OverflowSeen h := by
    rintro ⟨edge,member,why⟩
    rcases List.mem_append.mp member with early | last
    · exact ⟨edge,early,why⟩
    · cases List.mem_singleton.mp last
      obtain ⟨q,_,seen,_,number,_⟩ := why
      cases Option.some.inj (call.symm.trans seen)
      change (230 : Nat) = 228 at number
      contradiction
  have overflow : OverflowCleanup installed (h ++ [e]) u := by
    intro seen
    have old := prior seen
    obtain ⟨_,⟨i,q,t,atI,atQ,atT,limit,child,reply⟩,_⟩ := inv.endpoint.overflow old
    rw [mon]
    exact ⟨trivial,⟨i,q,t,atI,atQ,atT,limit,child,reply⟩,fun _ => pipes old⟩
  have endpoint : Endpoint installed (h ++ [e]) u w :=
    ⟨memory,trace.tail,trace.channels,by rw [mon]; exact inv.endpoint.monitor,trace.bytes,trace.nsm,
      facts.after,overflow,refined,quiet,process,noKvm⟩
  refine ⟨⟨facts,endpoint,trace.sources.extend,?_,?_,
    inv.index_of_keep trace.plan (.noSent trace.plan (.of_nonwrite call (by decide : (230 : Nat) ≠ 1)))⟩,trace.plan,trace.requests,?_⟩
  · intro _
    refine ⟨?_,?_,?_⟩
    · intro q seen
      cases Option.some.inj (call.symm.trans seen)
      exact of_decide_eq_true rfl
    · intro q seen _ number
      cases Option.some.inj (call.symm.trans seen)
      change (230 : Nat) = 2 at number
      contradiction
    · simp [e,empty]
  · rw [trace.plan]
    exact .keep rfl rfl
  · intro same
    have phases := congrArg (·.phase) same
    rw [mon,phase] at phases
    contradiction

end ProvableZdr.Gate.Proof.Cleanup
