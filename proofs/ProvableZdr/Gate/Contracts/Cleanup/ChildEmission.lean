import ProvableZdr.Gate.Contracts.Cleanup.CallTrace
import ProvableZdr.Gate.Contracts.Cleanup.Calls

namespace ProvableZdr.Gate.Proof.Cleanup
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- A kill or wait for a tracked child cannot follow a deadline overflow:
the active attempt after overflow has no child. Both returns preserve the
wire plan even if the reference session changes to terminal cleanup. -/
theorem child_call_effect {h s w d u es c} (inv : Invariant installed h s w)
    (call : (Edge.mk s d u es).call = some c) (nr : c.nr = 61 ∨ c.nr = 62)
    (child : ∃ i q tid, (monAt installed h).active = some i ∧
      (monAt installed h).attempts[i]? = some q ∧ q.child = some tid)
    (valid : (monAt installed (h ++ [⟨s,d,u,es⟩])).valid = true)
    (stream : es.filterMap installed.vsock.output = []) (log : u.external.drivers.nsmRequests = s.external.drivers.nsmRequests)
    (facts : EdgeFacts installed ⟨s,d,u,es⟩) (memory : MachineCuts installed (h ++ [⟨s,d,u,es⟩]) u w)
    (refined : Refinement installed (h ++ [⟨s,d,u,es⟩]) u w) (process : Pid1ProcessFacts u.external)
    (quiet : Pid1SignalsQuiet u.external) (noKvm : VM.NoKvm u.external) :
    let e := Edge.mk s d u es
    Effect installed h w e w ∧ planned installed (h ++ [e]) w = planned installed h w ∧
      (installed.nsm.observe e).1 = [] := by
  let e := Edge.mk s d u es
  have allowed : c.nr ∈ [2,3,34,61,62,230] := by rcases nr with n | n <;> simp [n]
  have trace := cleanup_call_trace inv call allowed stream log
  have prior : ¬ OverflowSeen h := by
    intro bad
    obtain ⟨_,⟨i,q,_,active,row,_,_,absent,_⟩,_⟩ := inv.endpoint.overflow bad
    obtain ⟨j,r,t,live,found,present⟩ := child
    cases Option.some.inj (active.symm.trans live)
    cases Option.some.inj (row.symm.trans found)
    rw [absent] at present
    contradiction
  have after : OverflowCleanup installed (h ++ [e]) u := by
    rintro ⟨edge,member,overflow⟩
    rcases List.mem_append.mp member with old | last
    · exact (prior ⟨edge,old,overflow⟩).elim
    · cases List.mem_singleton.mp last
      obtain ⟨other,_,seen,_,overflowNr,_⟩ := overflow
      cases Option.some.inj (call.symm.trans seen)
      omega
  have ep : Endpoint installed (h ++ [e]) u w :=
    ⟨memory,trace.tail,trace.channels,valid,trace.bytes,trace.nsm,facts.after,after,refined,quiet,process,noKvm⟩
  refine ⟨⟨facts,ep,trace.sources.extend,fun bad => (prior bad).elim,?_,
    inv.index_of_keep trace.plan (.noSent trace.plan (.of_nonwrite call (by rcases nr with n | n <;> omega)))⟩,trace.plan,trace.requests⟩
  rw [trace.plan]
  exact .keep rfl rfl

end ProvableZdr.Gate.Proof.Cleanup
