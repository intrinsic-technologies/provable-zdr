import ProvableZdr.Gate.Contracts.Cleanup.TruncateProjection

namespace ProvableZdr.Gate.Proof.Cleanup
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

/-- Assemble the full open effect from the physical reply's trace and observed
truncation transition. The fatal transition can occur on this same edge. -/
theorem observed_truncate_effect {h s w u answers es c dest actions}
    (inv : Invariant installed h s w)
    (seen : (Edge.mk s (.reply answers) u es).call = some c) (pid : c.tid = pid1) (nr : c.nr = 2)
    (trace : CleanupCallTrace h w ⟨s,.reply answers,u,es⟩)
    (obs : RetryObservation .truncating ⟨s,.reply answers,u,es⟩ dest actions)
    (late : dest = .paused ∨ dest = .retryTruncate)
    (process : Pid1ProcessFacts u.external) (quiet : Pid1SignalsQuiet u.external)
    (retry : (monAt installed h).session.phase ≠ .retryTruncate)
    (paused : (monAt installed h).session.phase ≠ .paused)
    (files : OnlyModelFile ⟨s,.reply answers,u,es⟩) (sockets : EngineSocketFree u)
    (tty : ∀ t, ttyWritten s u t = []) (exec : ExecStdio ⟨s,.reply answers,u,es⟩)
    (memory : MachineCuts installed (h ++ [⟨s,.reply answers,u,es⟩]) u w)
    (refined : Refinement installed (h ++ [⟨s,.reply answers,u,es⟩]) u w)
    (noKvm : VM.NoKvm u.external) (pipes : OverflowSeen h → NoGatePipes s ∧ NoGatePipes u) :
    Effect installed h w ⟨s,.reply answers,u,es⟩ w := by
  let e := Edge.mk s (.reply answers) u es
  have silent : e.events.filterMap installed.vsock.output = [] := by
    cases obs with
    | quiet => rcases late with eq | eq <;> cases eq
    | failed silent _ _ _ _ _ _ => exact silent
    | finished silent _ _ _ _ _ => exact silent
  obtain ⟨nextPhase,activeRow,attemptRows,isValid⟩ := truncate_monitor_projection retry paused obs late
  have facts : EdgeFacts installed e := by
    refine ⟨files,inv.endpoint.sockets,sockets,tty,?_,exec⟩
    intro q call
    cases Option.some.inj (seen.symm.trans call)
    simp [permittedCall,pid,nr]
  have overflow : OverflowCleanup installed (h ++ [e]) u := by
    intro later
    have old : OverflowSeen h := by
      obtain ⟨x,member,why⟩ := later
      rcases List.mem_append.mp member with early | last
      · exact ⟨x,early,why⟩
      · cases List.mem_singleton.mp last
        obtain ⟨q,_,call,_,number,_⟩ := why
        cases Option.some.inj (seen.symm.trans call)
        omega
    obtain ⟨_,⟨i,q,t,active,lookup,sample,overflow,child,reply⟩,_⟩ := inv.endpoint.overflow old
    refine ⟨?_,⟨i,q,t,activeRow.trans active,?_,sample,overflow,child,reply⟩,fun _ => (pipes old).2⟩
    · rw [nextPhase]
      rcases late with rfl | rfl <;> trivial
    · rw [attemptRows]; exact lookup
  have after : Endpoint installed (h ++ [e]) u w :=
    ⟨memory,trace.tail,trace.channels,isValid.trans inv.endpoint.monitor,trace.bytes,trace.nsm,
      sockets,overflow,refined,quiet,process,noKvm⟩
  refine ⟨facts,after,trace.sources.extend,?_,?_,
    inv.index_of_keep trace.plan (.noSent trace.plan (.of_nonwrite seen (by omega)))⟩
  · intro old
    refine ⟨?_,fun _ _ _ _ _ => (pipes old).1,?_⟩
    · intro q call
      cases Option.some.inj (seen.symm.trans call)
      omega
    · intro id bytes
      change SocketOp.stream id bytes ∉ e.events.filterMap installed.vsock.output
      rw [silent]
      simp
  · rw [trace.plan]
    exact .keep rfl rfl

end ProvableZdr.Gate.Proof.Cleanup
