import ProvableZdr.Gate.Proof.Sub.Pid1Entries.Carrier
import ProvableZdr.Gate.Proof.Sub.ReadParts.ProtocolAttempts
import ProvableZdr.Gate.Contracts.Wire.ObservedRead
import ProvableZdr.Gate.Proof.Engine

/-! # The fresh active attempt (`FreshActive`) along the read section

`Since.fresh` (`Carrier.lean`) says that the monitor's active attempt, if any, has no pipe and an
open input. It holds at the record point (a receiving phase: no attempt is active) and it is kept
by every edge of the walk:

* an edge that records no call, emits nothing on the socket and leaves the NSM log alone leaves
  the whole monitor as it was, but for its position (`monAt_snoc_quiet`);
* a session read feeds the monitor at most one input, and `feed` either keeps the active attempt's
  pipes and input, finishes it, or makes a new `{beginAt := pos}` active (`FreshActive.feed`,
  `FreshActive.read`). -/

namespace ProvableZdr.Gate.Proof.Pid1Entries
open Spec Spec.Gate LinuxUser LinuxUserPrelude
open Contracts.Wire

local syntax "observationPrivate%" ident : term
local macro_rules
  | `(observationPrivate% $n:ident) => pure (Lean.mkIdent (Lean.mkPrivateNameCore
      `ProvableZdr.Spec.Gate.Observation (`ProvableZdr.Spec.Gate ++ n.getId)))
local syntax "unfold_observation " ident (Lean.Parser.Tactic.location)? : tactic
local macro_rules
  | `(tactic| unfold_observation $n:ident $[$loc]?) =>
    `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `ProvableZdr.Spec.Gate.Observation (`ProvableZdr.Spec.Gate ++ n.getId))) $[$loc]?)

/-- With no attempt active, the active attempt is fresh. -/
theorem FreshActive.of_none {a : Monitor} (none : a.active = none) : FreshActive a := by
  intro i q act _
  rw [none] at act
  cases act

/-- In a receiving phase no attempt is active. -/
theorem FreshActive.of_receiving {h : List Edge}
    (reading : Receiving (monAt installed h).session.phase) : FreshActive (monAt installed h) :=
  FreshActive.of_none (ReadParts.active_none_of_receiving reading)

/-- The monitor after one more edge. -/
theorem monAt_snoc' (h : List Edge) (e : Edge) :
    monAt installed (h ++ [e]) =
      {observe installed (monAt installed h) e with pos := (monAt installed h).pos + 1} := by
  simp [monAt, monitor, List.foldl_append]

/-- An edge with no call, no socket output and no NSM traffic leaves the monitor as it was, but
for its position. -/
theorem monAt_snoc_quiet {h : List Edge} {e : Edge} (noCall : e.call = none)
    (outNil : e.events.filterMap installed.vsock.output = [])
    (nsmNil : installed.nsm.observe e = ([], [])) :
    monAt installed (h ++ [e]) = {monAt installed h with pos := (monAt installed h).pos + 1} := by
  have obs : observe installed (monAt installed h) e = monAt installed h := by
    unfold observe
    simp [Id.run, noCall, outNil, nsmNil]; rfl
  rw [monAt_snoc', obs]

/-- `FreshActive` across an edge that leaves the monitor alone but for its position. -/
theorem FreshActive.snoc_quiet {h : List Edge} {e : Edge}
    (same : monAt installed (h ++ [e]) = {monAt installed h with pos := (monAt installed h).pos + 1})
    (fresh : FreshActive (monAt installed h)) : FreshActive (monAt installed (h ++ [e])) := by
  rw [same]
  exact fresh

/-- A monitor whose active attempt is the one just pushed, `{beginAt := p}`. -/
theorem fresh_of_push {m : Monitor} {xs : Array Attempt} {i p : Nat} (act : m.active = some i)
    (att : m.attempts = xs.push {beginAt := p}) (hi : i = xs.size) : FreshActive m := by
  intro j q act' got
  rw [act] at act'
  cases act'
  rw [att, hi] at got
  simp only [Array.getElem?_push_size, Option.some.injEq] at got
  subst got
  exact ⟨rfl, rfl⟩

/-- `feed` keeps the active attempt fresh: it finishes it, keeps its pipes and input, or makes a
new `{beginAt := pos}` active. -/
theorem FreshActive.feed {a : Monitor} (inp : Input) (fresh : FreshActive a) :
    FreshActive ((observationPrivate% feed) a inp) := by
  unfold_observation feed
  simp only [Id.run, pure]
  repeat' split
  all_goals first
    | exact fresh
    | exact FreshActive.of_none rfl
    | (rename_i hne; exact fresh_of_push rfl rfl (by simpa using hne))

/-- A session read keeps the active attempt fresh, whatever it returns. -/
theorem FreshActive.read {e : Edge} {c : Call} {ch : SessionFd} {a : Monitor}
    (fd : SessionFd.call ch installed e c) (call : e.call = some c) (parent : c.tid = pid1)
    (read : c.nr = 0) (quiet : e.events = [])
    (log : e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests)
    (fresh : FreshActive a) : FreshActive (observe installed a e) := by
  obtain ⟨s,d,u,es⟩ := e
  change es = [] at quiet
  subst es
  obtain ⟨_,_,file,atFd,_,peer⟩ := fd
  have ns := nsm_silent (e := ⟨s,d,u,[]⟩) log
  unfold observe
  simp only [call, Option.bind_some, atFd, peer, ns, List.filterMap_nil, List.forIn'_nil,
    List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte, parent, read,
    Id.run, bind, pure, forIn]
  simp
  repeat' first | exact fresh | exact FreshActive.feed _ fresh | split

end ProvableZdr.Gate.Proof.Pid1Entries
