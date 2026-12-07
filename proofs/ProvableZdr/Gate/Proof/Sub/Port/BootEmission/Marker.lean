import ProvableZdr.Gate.Contracts.Boot.Emission
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.MarkerCalls.Edges
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.HeartbeatReplies.Common

namespace ProvableZdr.Gate.Proof.Boot
open Spec Spec.Gate LinuxUser LinuxUserPrelude

/-- Combine the monitor and trace observations of a silent PID-1 call. -/
theorem boot_quiet_call {h : List Edge} {e : Edge} {c : Call}
    (seen : e.call = some c) (who : c.tid = pid1)
    (out : e.events.filterMap installed.vsock.output = [])
    (log : e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests)
    (noExit : e.events.filterMap (fun ev => match ev with
      | .exit pid status => some (pid, status)
      | _ => none) = [])
    (inputs : SameSources (rxAt installed h) (rxAt installed (h ++ [e])))
    (sockets : socketHistory installed (history (h ++ [e])) = socketHistory installed (history h))
    (mon : observe installed (monAt installed h) e = monAt installed h) :
    NoEmission h e.before e.decision e.after e.events := by
  cases e
  refine ⟨out, nsm_silent log, boot_parent_received inputs ?_ noExit, sockets, ?_⟩
  · exact (Files.actor_of_call seen).trans (congrArg some who)
  · rw [K2a.monAt_snoc, mon]

private theorem marker_quiet {h s answers u es c}
    (seen : (Edge.mk s (.reply answers) u es).call = some c) (who : c.tid = pid1)
    (empty : es = []) (log : u.external.drivers.nsmRequests = s.external.drivers.nsmRequests)
    (phase : (monAt installed h).session.phase = .attest)
    (fresh : Stage.fresh.Holds h)
    (classified : (c.nr = 2 ∧ c.args.arg2 ≠ 0x80201) ∨
       (c.nr = 0 ∧ ∀ f, (Edge.mk s (.reply answers) u es).callFile c = some f → f.target = .file 6) ∨
       c.nr = 3 ∨ c.nr = 9) :
    NoEmission h s (.reply answers) u es := by
  subst es
  let e := Edge.mk s (.reply answers) u []
  have ns : installed.nsm.observe e = ([], []) := nsm_silent log
  have idle := (attest_phase phase).1
  have hist : socketHistory installed (history (h ++ [e])) = socketHistory installed (history h) := by
    refine (K2a.fresh_step (e := e) (fun x found => ?_) rfl fresh).1.trans fresh.1.symm
    rw [seen] at found
    cases found
    rcases classified with ⟨nr, _⟩ | ⟨nr, _⟩ | nr | nr <;> rw [nr] <;> decide
  have quiet (inputs : SameSources (rxAt installed h) (rxAt installed (h ++ [e])))
      (observer : observe installed (monAt installed h) e = monAt installed h) :
      NoEmission h s (.reply answers) u [] :=
    boot_quiet_call seen who rfl log rfl inputs hist observer
  rcases classified with ⟨nr, flags⟩ | ⟨nr, kind⟩ | nr | nr
  · exact quiet (boot_send_open_sources seen (.inr nr) log).1
      (open_monitor seen who nr flags phase idle rfl ns)
  · cases slot : e.callFile c with
    | some f =>
      exact quiet (boot_read_sources seen nr who slot (.inl (kind f slot)) log)
        (marker_monitor _ seen who nr slot (kind f slot) phase idle rfl ns)
    | none =>
      have inputs : SameSources (rxAt installed h) (rxAt installed (h ++ [e])) := by
        simp [SameSources, rxAt, received, List.filterMap_append, seen, who, nr, slot, ns,
          guard, bind, Option.bind, failure, Alternative.failure, e]
      apply quiet inputs
      cases result : c.result <;>
        simp [observe, seen, who, nr, slot, ns, phase, idle, result, boot_file_step_eq,
          Id.run, bind, pure, forIn, e]
  · exact quiet (socket_control_sources seen (.inr (.inr nr)) log)
      (socket_control_monitor seen who (.inr (.inr nr)) phase idle ns (.inl rfl))
  · have inputs : SameSources (rxAt installed h) (rxAt installed (h ++ [e])) := by
      simp [SameSources, rxAt, received, List.filterMap_append, seen, who, nr, ns,
        guard, bind, Option.bind, failure, Alternative.failure, e]
    apply quiet inputs
    cases result : c.result <;>
      simp [observe, seen, who, nr, ns, phase, idle, result, boot_file_step_eq, Id.run, bind, pure, forIn, e]

/-- A regular marker read or close, either boot open, and the paging probe are silent. -/
theorem marker_reply_noEmission {h s w answers u es c}
    {call : KernelData.PendingSyscall s.external pid1}
    (k : Carried h s w (.reply answers) u es call.task call.entry)
    (chain : callers h ∈ markerChains)
    (pend : s.external.pendingSyscall? pid1 = some call)
    (seen : (Edge.mk s (.reply answers) u es).call = some c) :
    NoEmission h s (.reply answers) u es := by
  obtain ⟨cur, _, ph⟩ := pendingSyscall_lookup call
  have row := (k.st.rows.2 call.task k.found).2.1 call.entry ph
  have site := K2a.site_of_row chain row (K2d.saved_site k.parts.machine k.found k.carries).1
  obtain ⟨c', observed, who, empty, log, kind⟩ := K2a.reply_core k chain row site call cur pend rfl rfl ph
  obtain rfl := Option.some.inj (seen.symm.trans observed)
  exact marker_quiet observed who empty log k.st.phase
    (K2a.row_fresh chain row) kind

end ProvableZdr.Gate.Proof.Boot
