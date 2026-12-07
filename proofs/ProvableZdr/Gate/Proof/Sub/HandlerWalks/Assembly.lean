import ProvableZdr.Gate.Proof.Sub.HandlerWalks.PostFork
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.Quiet

namespace ProvableZdr.Gate.Proof.Sub.HandlerWalks
open Spec Spec.Gate LinuxUser
open Pid1OpenSites.Launch

/-- The control and memory projections of a parent wrapper at its successor. -/
structure WrapperFrame (h : List Edge) (e : Edge) : Prop where
  after : ParentAfter e
  low : ∀ a, 0x1000 ≤ a → a < 0x3000 → Control.gateByte e.after a = none
  machine : Control.MachineControl (h ++ [e]) e.after

/-- Peer task and process rows on calls whose record updates no child evidence. -/
structure PeerRows (e : Edge) : Prop where
  events : e.events = []
  tasks : ∀ tid, tid ≠ pid1 → e.after.external.task? tid = e.before.external.task? tid
  groups : ∀ pid, pid ≠ .namespaceInit → e.after.external.process? pid = e.before.external.process? pid

/-- Fields read from the monitor row by the record assembly. -/
structure RowUpdate (h : List Edge) (e : Edge) (i : Nat) (f : Attempt → Attempt)
    (input : Option Input) : Prop where
  valid : (monAt installed (h ++ [e])).valid = true
  attempts : (monAt installed (h ++ [e])).attempts = (monAt installed h).attempts.modify i f
  session : (monAt installed (h ++ [e])).session = match input with
    | none => (monAt installed h).session
    | some x => Spec.Gate.step (monAt installed h).session x
  active : (monAt installed (h ++ [e])).active = (monAt installed h).active
  truncateAttempted : (monAt installed (h ++ [e])).truncateAttempted = (monAt installed h).truncateAttempted
  inputs : ∀ x, input = some x → LaunchInput x

/-- A closed monitor row contributes the valid and pending fields. Overflow can persist only
through close, while the per-call transport supplies the two child-history fields. -/
theorem launchCall_of_update {h s w d u es c i q f input}
    (inv : Invariant installed h s w) (site : siteAt h s = .launch)
    (cs : CallStep h ⟨s,d,u,es⟩ c i q) (post : ¬Prepare h s)
    (numbers : PostForkNumbers) (closeSite : ParentCloseSite) (forkSite : ForkSite)
    (sleepSite : SleepSite) (waitSite : WaitSite) (markerSite : MarkerReadSite)
    (outputSite : OutputReadSite) (events : es.filterMap installed.vsock.output = [])
    (log : u.external.drivers.nsmRequests = s.external.drivers.nsmRequests) (wrapper : WrapperFrame h ⟨s,d,u,es⟩)
    (row : RowUpdate h ⟨s,d,u,es⟩ i f input)
    (closeState : c.nr = 3 → OverflowSeen h →
      (monAt installed (h ++ [⟨s,d,u,es⟩])).session = (monAt installed h).session ∧
      (monAt installed (h ++ [⟨s,d,u,es⟩])).active = (monAt installed h).active ∧
      (monAt installed (h ++ [⟨s,d,u,es⟩])).attempts = (monAt installed h).attempts ∧
      (monAt installed (h ++ [⟨s,d,u,es⟩])).truncateAttempted = (monAt installed h).truncateAttempted)
    (closePipes : c.nr = 3 → NoGatePipes s → NoGatePipes u)
    (histories : AttemptRefinement installed (history (h ++ [⟨s,d,u,es⟩])) ∧
      ChildLifetime (h ++ [⟨s,d,u,es⟩]) u) : LaunchCall h ⟨s,d,u,es⟩ := by
  obtain ⟨nr, allowed, files, _⟩ :=
    postFork_observation inv site cs post numbers closeSite markerSite outputSite
  have onlyClose := overflow_only_close inv site cs post numbers forkSite sleepSite waitSite markerSite outputSite
  refine ⟨allowed, files, events, log, wrapper.after, wrapper.low, row.valid,
    pending_of_session inv cs.active row.session row.inputs, ?_, ?_, wrapper.machine,
    histories.1, histories.2⟩
  · intro extended
    have nonclock : c.nr ≠ 228 := (by decide : ∀ n ∈ [0,3,57,61,62,230], n ≠ 228) _ nr
    have old := (overflowSeen_iff cs.call nonclock).mp extended
    have nr := onlyClose old
    exact overflow_of_close inv cs.call nr wrapper.after (closeState nr) (closePipes nr) extended
  · intro old other seen
    cases Option.some.inj (cs.call.symm.trans seen)
    rw [onlyClose old]
    decide

/-- Each of the four transported updates consumes the exact modification and validity proof
of the same active row, and gets its parent window from the wrapper return. -/
theorem transported_row {nr : Nat} {R : Edge → Call → Monitor → Attempt → Int →
      (Attempt → Attempt) → Prop} (transport : Transport nr R)
    {h s w d u es c n i q f input} (inv : Invariant installed h s w)
    (step : Engine.step P s d = .next u es) (cs : CallStep h ⟨s,d,u,es⟩ c i q)
    (number : c.nr = nr) (result : c.result = some n) (row : R ⟨s,d,u,es⟩ c (monAt installed h) q n f)
    (update : RowUpdate h ⟨s,d,u,es⟩ i f input) (after : ParentAfter ⟨s,d,u,es⟩) :
    AttemptRefinement installed (history (h ++ [⟨s,d,u,es⟩])) ∧ ChildLifetime (h ++ [⟨s,d,u,es⟩]) u :=
  transport inv step cs number result row update.attempts update.valid (parentInWindow_of_user after.user)

end ProvableZdr.Gate.Proof.Sub.HandlerWalks
