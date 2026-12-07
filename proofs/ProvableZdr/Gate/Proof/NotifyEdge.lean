import ProvableZdr.Gate.Proof.SiteCase

/-!
# Child-exit notifications at the gate's sites

With no current task and a child notification pending, the engine only
accepts a reply, and `KernelData.notifyParent` emits `[.exit pid status]`
(`notify_reply_events`). Such an edge completes no call, emits no
VSOCK output and observes no NSM request, so the monitor moves only its
position and the socket history is unchanged (`call_free_monitor`); but the
`.exit` event extends `rxAt`'s endings, so it is an emitting edge and every
non-launch site's `GatePost` must cover it (`NotifyPost`).
-/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude

/-- A child-exit notification reply. -/
def NotifyEdge (s : KernelState) (d : Decision) : Prop :=
  s.external.current = none ∧ s.external.notifyingChild.isSome ∧ ∃ answers, d = .reply answers

/-- A call-free edge with no VSOCK output and an unchanged NSM log moves the
monitor only by its position and keeps the socket history. -/
theorem call_free_monitor {h s d u es} (call : (Edge.mk s d u es).call = none)
    (out : es.filterMap installed.vsock.output = [])
    (log : u.external.drivers.nsmRequests = s.external.drivers.nsmRequests) :
    monAt installed (h ++ [⟨s,d,u,es⟩]) = {monAt installed h with pos := (monAt installed h).pos + 1} ∧
      socketHistory installed (history (h ++ [⟨s,d,u,es⟩])) = socketHistory installed (history h) := by
  have nsm : installed.nsm.observe ⟨s,d,u,es⟩ = ([],[]) := nsm_silent (e := ⟨s,d,u,es⟩) log
  have observed : observe installed (monAt installed h) ⟨s,d,u,es⟩ = monAt installed h := by
    simp [observe,call,nsm,out]
  refine ⟨?_,?_⟩
  · have fold : monAt installed (h ++ [⟨s,d,u,es⟩]) =
        {(observe installed (monAt installed h) ⟨s,d,u,es⟩) with pos := (monAt installed h).pos + 1} := by
      simp only [monAt,monitor,history,List.foldl_append,List.foldl_cons,List.foldl_nil]
    rw [fold,observed]
  · simp [socketHistory,history,List.foldl_append,call,out]

/-- The site post of a child-exit notification at any non-launch site (named
premise, shared). -/
def NotifyPost (MachineInv : KernelState → Prop) : Prop :=
  ∀ {h s w d u es site}, Invariant installed h s w → MachineInv s → gateSite h s d = site →
    site ≠ .launch → NotifyEdge s d → Engine.step P s d = .next u es → GatePost site h s w d

end ProvableZdr.Gate.Proof
