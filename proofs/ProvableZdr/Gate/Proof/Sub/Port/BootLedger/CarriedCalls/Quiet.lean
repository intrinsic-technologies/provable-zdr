import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.FreshNetwork
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.CarriedCalls.Network

/-! # Boot ledger: edges that leave PID 1's call untouched

A no-op schedule of PID 1 and a network event keep PID 1's task, its call and every socket-wrapper
row (`outcome_of_frame`). -/

namespace ProvableZdr.Gate.Proof.Boot
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.EngineProjection
open LinuxUser.Machine CallSetup

/-- An edge that keeps PID 1's task and frames every row. -/
theorem outcome_of_frame {h s w d u es task entry} (k : Carried h s w d u es task entry)
    (c : callers h ∈ socketChains)
    (tasks : ∀ t, u.external.task? t = s.external.task? t)
    (fr : RowFrame h s (h ++ [⟨s, d, u, es⟩]) u)
    (phase : (monAt installed (h ++ [⟨s, d, u, es⟩])).session.phase = .attest)
    (session : rawAt installed (h ++ [⟨s, d, u, es⟩]) = rawAt installed h) :
    CarriedOutcome (callers h) h s d u es entry := by
  have foundU : u.external.task? pid1 = some task := (tasks pid1).trans k.found
  obtain ⟨rowP, rowB⟩ := saved_rows k.st c k.found
  refine ⟨fun t task' f => k.st.only t task' ((tasks t).symm.trans f), phase, session,
    fun v shown => ?_, fun task' f ph => ?_, fun task' wait f ph => ?_⟩
  · rw [scrub_none_of_carries foundU k.carries] at shown
    cases shown
  · obtain rfl := Option.some.inj (f.symm.trans foundU)
    exact wrapperRow_transport c fr (rowP ph)
  · obtain rfl := Option.some.inj (f.symm.trans foundU)
    exact wrapperRow_transport c fr (rowB wait ph)

/-- The monitor and the session stream across a silent edge with no call. -/
theorem silent_observations {h s w d u es task entry} (k : Carried h s w d u es task entry)
    (call : (Edge.mk s d u es).call = none) (empty : es = [])
    (log : u.external.drivers.nsmRequests = s.external.drivers.nsmRequests) :
    (monAt installed (h ++ [⟨s, d, u, es⟩])).session.phase = .attest ∧
      rawAt installed (h ++ [⟨s, d, u, es⟩]) = rawAt installed h := by
  subst empty
  exact (InitialRecordAction.idle call rfl).observations k.inv.endpoint.channels log k.st.phase

/-- A no-op schedule of PID 1 while it waits for its reply. -/
theorem outcome_stutter {h s w task entry} (k : Carried h s w (.schedule pid1) s [] task entry)
    (c : callers h ∈ socketChains) :
    CarriedOutcome (callers h) h s (.schedule pid1) s [] entry := by
  have call : (Edge.mk s (.schedule pid1) s []).call = none := rfl
  obtain ⟨phase, session⟩ := silent_observations k call rfl rfl
  exact outcome_of_frame k c (fun _ => rfl)
    ⟨fun st old => Stage.Holds.quiet call rfl old, fun _ => rfl, fun _ p => p, fun _ => rfl, fun _ _ p => p,
      fun _ p => p, fun _ p => p⟩
    phase session

/-- A network event. -/
theorem outcome_network {h s w id event u es task entry}
    (k : Carried h s w (.network id event) u es task entry) (c : callers h ∈ socketChains) :
    CarriedOutcome (callers h) h s (.network id event) u es entry := by
  have vs := k.parts.machine.sockets
  have empty := network_no_events vs k.step
  subst empty
  have view := network_view k.step
  have call : (Edge.mk s (.network id event) u []).call = none := rfl
  obtain ⟨phase, session⟩ := silent_observations k call rfl (view_nsm view)
  exact outcome_of_frame k c (view_task view)
    ⟨fun st old => Stage.Holds.quiet call rfl old, view_sockId view,
      fun _ p => network_peerFd vs k.step p, view_byte view, fun _ _ => network_livePeerFd k.step,
      fun _ fresh => fresh.network k.step, fun _ => network_peerFd vs k.step⟩
    phase session

/-- Dispatch on the decision: the stutter and network cases are closed here; the reply to the
pending call and the resume of the blocked call are the per-call obligations. -/
theorem outcome_by_turn {h s w d u es task entry} (k : Carried h s w d u es task entry)
    (c : callers h ∈ socketChains)
    (reply : ∀ answers (call : KernelData.PendingSyscall s.external pid1), d = .reply answers →
      s.external.current = some pid1 → s.external.pendingSyscall? pid1 = some call →
      call.task = task → call.entry = entry → task.phase = .syscall entry →
      CarriedOutcome (callers h) h s d u es entry)
    (resume : ∀ answers wait, d = .resume pid1 answers → task.phase = .blocked entry wait →
      s.external.current ≠ some pid1 → CarriedOutcome (callers h) h s d u es entry) :
    CarriedOutcome (callers h) h s d u es entry := by
  have turn := carried_turn k
  cases turn with
  | stutter cur ph => exact outcome_stutter k c
  | network => exact outcome_network k c
  | reply call cur pend t e ph => exact reply _ call rfl cur pend t e ph
  | resume wait ph off => exact resume _ wait rfl ph off

end ProvableZdr.Gate.Proof.Boot
