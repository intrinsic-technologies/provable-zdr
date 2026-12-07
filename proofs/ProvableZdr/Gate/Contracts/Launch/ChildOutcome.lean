import ProvableZdr.Gate.Proof.Invariant

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude

inductive PreExecOutcome where
  | execCommitted
  | markerWritten
  | reporterBlocked
  deriving DecidableEq

/-- Classify completed child calls on the engine path or the attempt's status
pipe. A blocked write with no return value leaves the outcome pending. -/
def preExecObservation (tid : Tid) (status : PipeId) (e : Edge) : Option PreExecOutcome := do
  if executed e tid then return .execCommitted
  let c ← e.call
  guard (c.tid == tid)
  guard (c.nr == 1 && c.args.arg3 == 1)
  let file ← e.callFile c
  guard (file.target == .pipe status)
  let result ← c.result
  return if result == 1 then .markerWritten else .reporterBlocked

/-- Only edges strictly after this attempt's successful fork enter the search. -/
def firstPreExecOutcome (tid : Tid) (status : PipeId) (afterFork : List Edge) :=
  afterFork.findSome? (preExecObservation tid status)

/-- Once observed, the first outcome survives arbitrary scheduling, later
child exit, parent reads and wait4. -/
theorem firstPreExecOutcome_append {tid status prior outcome}
    (seen : firstPreExecOutcome tid status prior = some outcome) (suffix : List Edge) :
    firstPreExecOutcome tid status (prior ++ suffix) = some outcome := by
  unfold firstPreExecOutcome at seen ⊢
  rw [List.findSome?_append, seen]
  rfl

/-- The induction step for a pending attempt inspects just the newly accepted edge. -/
theorem firstPreExecOutcome_snoc {tid status prior}
    (pending : firstPreExecOutcome tid status prior = none) (edge : Edge) :
    firstPreExecOutcome tid status (prior ++ [edge]) = preExecObservation tid status edge := by
  unfold firstPreExecOutcome at pending ⊢
  rw [List.findSome?_append, pending]
  cases obs : preExecObservation tid status edge <;> simp [List.findSome?, obs]

private theorem accepted_edge {m h s} (reach : Reached m h s) {edge : Edge}
    (member : edge ∈ h) :
    Engine.step P edge.before edge.decision = .next edge.after edge.events := by
  induction reach with
  | boot => simp at member
  | snoc prior step ih =>
    rcases List.mem_append.mp member with old | last
    · exact ih old
    · obtain rfl := List.mem_singleton.mp last
      exact step

/-- Split the monitored attempt at an accepted PID-1 fork reply whose
positive return value is this child's TID. The suffix ends at the attempt's
own boundary, even when the reached history continues into later attempts. -/
theorem forked_attempt_suffix {h s w} {idx : Nat} {q : Attempt} {tid : Tid} (inv : Invariant installed h s w)
    (recorded : (monAt installed h).attempts[idx]? = some q) (child : q.child = some tid) :
    ∃ prior fork afterFork c, attemptEdges (history h) q = prior ++ fork :: afterFork ∧
      Engine.step P fork.before fork.decision = .next fork.after fork.events ∧
      fork.call = some c ∧ c.tid = pid1 ∧ c.nr = 57 ∧ c.result = some (Int.ofNat tid.val) := by
  obtain ⟨_, _, fork, member, c, call, who, nr, result⟩ :=
    (inv.endpoint.refined.attempts.processes idx q recorded).child tid child
  obtain ⟨prior, afterFork, split⟩ := List.append_of_mem member
  exact ⟨prior, fork, afterFork, c, split, accepted_edge inv.reached
    (List.mem_of_mem_take (List.mem_of_mem_drop member)), call, who, nr, result⟩

/-- A completed exec is visible even when completion runs as a staged exec
reply with no ordinary syscall return. -/
theorem preExecObservation_of_exec {edge tid status} (exec : executed edge tid = true) :
    preExecObservation tid status edge = some .execCommitted := by
  simp [preExecObservation, exec]

end ProvableZdr.Gate.Proof
