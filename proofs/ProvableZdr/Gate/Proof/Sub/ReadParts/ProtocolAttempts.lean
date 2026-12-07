import ProvableZdr.Gate.Proof.Sub.ReadParts.ProtocolMonitor
import ProvableZdr.Gate.Proof.Launch.AttemptMonitorHistory

/-!
# The attempt history after a PID-1 read at the read site

The `attempts` field of `ReadSuccessor`. At the read site the monitor is
`Receiving`, so no attempt is active, and every recorded attempt finished
before the current edge (`StrictWindowInv`): appending the read leaves each
old attempt's edge window unchanged. The read feeds the monitor at most one
input (`.wire` or `.eof`) and touches no attempt record, so the attempt array
either stays the same or gains one fresh attempt `{beginAt := |h|}`, whose
window is empty and whose recorded fields are all vacuous.

`readSuccessor_attempts_of` takes the two facts owned elsewhere as explicit
hypotheses: `ReadSitePhase` and `ReadReplyFrame`.
-/

namespace ProvableZdr.Gate.Proof.ReadParts
open Spec Spec.Gate LinuxUser LinuxUserPrelude Contracts.Wire GateContract
open ProvableZdr.Gate.Contracts.Attempt (feed_def)

set_option quotPrecheck false
local notation "Feed" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.feed

/-- Outside a SENDING phase, `feed` touches no attempt record: it at most pushes a fresh one. -/
theorem feed_attempts_of_not_sending {a : Monitor} {input : Input}
    (quiet : ∀ f nx, a.session.phase = Phase.sending f nx → False) :
    (Feed a input).attempts = a.attempts ∨ (Feed a input).attempts = a.attempts.push {beginAt := a.pos} := by
  rw [feed_def]
  simp only [Id.run]
  repeat' split
  all_goals first
    | exact (quiet _ _ ‹_›).elim
    | exact .inl rfl
    | exact .inr rfl

/-- The monitor's attempt array after a PID-1 session read at the read site. -/
theorem read_attempts {h s w d u es c} (inv : Invariant installed h s w) (hist : h ≠ [])
    (site : siteAt h s = .readFrame) (reading : Receiving (monAt installed h).session.phase)
    (call : (Edge.mk s d u es).call = some c) (pid : c.tid = pid1) (nr : c.nr = 0)
    (output : es.filterMap installed.vsock.output = []) (nsm : installed.nsm.observe ⟨s,d,u,es⟩ = ([],[])) :
    (monAt installed (h ++ [⟨s,d,u,es⟩])).attempts = (monAt installed h).attempts ∨
      (monAt installed (h ++ [⟨s,d,u,es⟩])).attempts =
        (monAt installed h).attempts.push {beginAt := (monAt installed h).pos} := by
  let e := Edge.mk s d u es
  let a := monAt installed h
  obtain ⟨_,_,p,base,old,ch,_,_,cur,fd,_,_,len⟩ := (inv.endpoint.refined.wire hist).reading d u es c site call pid nr
  obtain ⟨file,lookup,_,peer⟩ := fd.2.2
  change e.callFile c = some file at lookup
  change installed.vsock.peer e.before file = some (3,5000) at peer
  have post : monAt installed (h ++ [e]) = {observe installed a e with pos := a.pos+1} := by
    simp only [a,monAt,monitor,List.foldl_append,List.foldl_cons,List.foldl_nil]
  change (monAt installed (h ++ [e])).attempts = a.attempts ∨
    (monAt installed (h ++ [e])).attempts = a.attempts.push {beginAt := a.pos}
  rw [post]
  have silent : e.events.filterMap installed.vsock.output = [] := output
  change e.call = some c at call
  change installed.nsm.observe e = ([],[]) at nsm
  have quiet : ∀ f nx, a.session.phase = Phase.sending f nx → False := by
    intro f nx hp; rw [hp] at reading; cases reading
  cases result : c.result with
  | none =>
    have same : observe installed a e = a := by
      simp [observe,call,pid,nr,lookup,peer,result,silent,nsm,Id.run,bind,pure,forIn] <;> split <;> rfl
    rw [same]; exact .inl rfl
  | some ret =>
    by_cases intr : ret = -4
    · subst ret
      have same : observe installed a e = a := by
        simp [observe,call,pid,nr,lookup,peer,result,silent,nsm,Id.run,bind,pure,forIn] <;> split <;> rfl
      rw [same]; exact .inl rfl
    by_cases pos : 0 < ret
    · cases copy : returnedBytes e c c.args.arg2 with
      | none =>
        have step : observe installed a e = {a with valid := false} := by
          simp [observe,call,pid,nr,lookup,peer,result,silent,nsm,intr,Int.not_le.mpr pos,copy,Id.run,bind,pure,forIn] <;> split <;> rfl
        rw [step]; exact .inl rfl
      | some bs =>
        have step : observe installed a e = Feed a (.wire bs) := by
          simp [observe,call,pid,nr,lookup,peer,result,silent,nsm,intr,Int.not_le.mpr pos,copy,Id.run,bind,pure,forIn] <;> split <;> rfl
        rw [step]; exact feed_attempts_of_not_sending quiet
    · have le := Int.le_of_not_gt pos
      have step : observe installed a e = Feed a .eof := by
        simp [observe,call,pid,nr,lookup,peer,result,silent,nsm,intr,le,Id.run,bind,pure,forIn] <;> split <;> rfl
      rw [step]; exact feed_attempts_of_not_sending quiet

/-! ### Attempt windows -/

/-- At a `Receiving` phase no attempt is active. -/
theorem active_none_of_receiving {h : List Edge} (reading : Receiving (monAt installed h).session.phase) :
    (monAt installed h).active = none := by
  cases ha : (monAt installed h).active with
  | none => rfl
  | some j =>
    obtain ⟨q, _, hok⟩ := (Contracts.Attempt.monitor_inv installed (history h)).active j ha
    generalize (monAt installed h).session.phase = p at reading hok
    cases reading <;> cases hok

/-- Between edges the monitor's windows lie strictly before the current position. -/
theorem strictWindow_of_invariant {h s w} (inv : Invariant installed h s w) :
    Launch.StrictWindowInv h.length (monAt installed h) :=
  Launch.strictWindowInv_monAt installed h fun k hk => Launch.send82Quiet_of_invariant inv k (Nat.le_of_lt hk)

/-- With no attempt active, every recorded attempt finished before the current edge. -/
theorem finished_before {h s w} (inv : Invariant installed h s w)
    (reading : Receiving (monAt installed h).session.phase) :
    ∀ (j : Nat) (q : Attempt), (monAt installed h).attempts[j]? = some q →
      ∃ f, q.finishAt = some f ∧ f < h.length := by
  have sw := strictWindow_of_invariant inv
  have act := active_none_of_receiving reading
  intro j q pos
  cases fin : q.finishAt with
  | none =>
    have open_ := (sw.win.open_iff j q pos).mp fin
    rw [act] at open_; cases open_
  | some f => exact ⟨f, rfl, (sw.lt j q pos).2 f fin⟩

theorem attemptEdges_snoc_finished {h : List Edge} {e : Edge} {q : Attempt} {f : Nat}
    (fin : q.finishAt = some f) (lt : f < h.length) :
    attemptEdges (history (h ++ [e])) q = attemptEdges (history h) q := by
  simp only [attemptEdges, fin, Option.getD_some]
  rw [List.take_append_of_le_length (by omega)]

/-- Appending an edge that leaves every old attempt finished and at most pushes a fresh
attempt keeps the attempt refinement: old windows are unchanged and the fresh one is empty. -/
theorem attempts_of_finished {h : List Edge} {e : Edge} (src : AttemptRefinement installed (history h))
    (finished : ∀ (j : Nat) (q : Attempt), (monAt installed h).attempts[j]? = some q →
      ∃ f, q.finishAt = some f ∧ f < h.length)
    (grow : (monAt installed (h ++ [e])).attempts = (monAt installed h).attempts ∨
      (monAt installed (h ++ [e])).attempts = (monAt installed h).attempts.push {beginAt := h.length}) :
    AttemptRefinement installed (history (h ++ [e])) := by
  have split_ : ∀ (j : Nat) (q : Attempt), (monitor installed (history (h ++ [e]))).attempts[j]? = some q →
      ((monitor installed (history h)).attempts[j]? = some q ∧
        attemptEdges (history (h ++ [e])) q = attemptEdges (history h) q) ∨ q = {beginAt := h.length} := by
    intro j q pos
    have old (prior : (monAt installed h).attempts[j]? = some q) :
        ((monitor installed (history h)).attempts[j]? = some q ∧
          attemptEdges (history (h ++ [e])) q = attemptEdges (history h) q) ∨ q = {beginAt := h.length} := by
      obtain ⟨f, fin, lt⟩ := finished j q prior
      exact .inl ⟨prior, attemptEdges_snoc_finished fin lt⟩
    change (monAt installed (h ++ [e])).attempts[j]? = some q at pos
    rcases grow with same | push
    · rw [same] at pos; exact old pos
    · rw [push, Array.getElem?_push] at pos
      split at pos
      · exact .inr (Option.some.inj pos).symm
      · exact old pos
  constructor
  · intro j q pos sink atSink
    rcases split_ j q pos with ⟨prior, stable⟩ | rfl
    · obtain ⟨r, origin⟩ := src.reader j q prior sink atSink
      exact ⟨r, ⟨by simpa only [stable] using origin.birth⟩⟩
    · simp at atSink
  · intro j q pos run pr
    rcases split_ j q pos with ⟨prior, stable⟩ | rfl
    · obtain ⟨r, d⟩ := src.drain j q prior run (by simpa only [childProjection, stable] using pr)
      exact ⟨r, ⟨by simpa only [stable] using d.origin.birth⟩,
        by simpa only [stable] using d.resumedRead, by simpa only [drainReads, stable] using d.readsAfterWait,
        by simpa only [drainReads, stable] using d.chain, by simpa only [drainReads, stable] using d.output,
        by simpa only [drainReads, stable] using d.eof⟩
    · simp [childProjection] at pr
  · intro j q pos drained run pr
    rcases split_ j q pos with ⟨prior, stable⟩ | rfl
    · obtain ⟨r, origin, turns⟩ := src.beforeWaitDrained j q prior drained run
        (by simpa only [childProjection, stable] using pr)
      exact ⟨r, ⟨by simpa only [stable] using origin.birth⟩, by simpa only [beforeChild, stable] using turns⟩
    · simp at drained
  · intro j q pos
    rcases split_ j q pos with ⟨prior, stable⟩ | rfl
    · exact stable ▸ src.processes j q prior
    · exact ⟨fun _ c => by simp at c, fun c => by simp at c, fun c => by simp at c, fun _ c => by simp at c⟩

/-! ### The `attempts` field -/

/-- The `attempts` field of `ReadSuccessor`, from the monitor phase at the read site and the
read's kernel frame. -/
theorem readSuccessor_attempts_core {h s w d u es c} (inv : Invariant installed h s w)
    (site : siteAt h s = .readFrame) (reading : Receiving (monAt installed h).session.phase)
    (call : (Edge.mk s d u es).call = some c) (pid : c.tid = pid1) (nr : c.nr = 0)
    (kernel : ReadKernelFrame ⟨s,d,u,es⟩) :
    AttemptRefinement installed (history (h ++ [⟨s,d,u,es⟩])) := by
  have hist := nonempty_at_wire_site inv (by rw [site]; intro eq; cases eq)
  have grow := read_attempts inv hist site reading call pid nr kernel.output (nsm_silent kernel.nsm)
  rw [(strictWindow_of_invariant inv).win.pos_eq] at grow
  exact attempts_of_finished inv.endpoint.refined.attempts (finished_before inv reading) grow

/-- `ReadSuccessor.attempts` with exactly `ReadSiteSuccessor`'s hypotheses, given the two
suppliers proved elsewhere (`ReadSitePhase` and `ReadReplyFrame`). -/
theorem readSuccessor_attempts_of (phase : ReadSitePhase) (frame : ReadReplyFrame) :
    ∀ {h s w d u es c}, Invariant installed h s w → MachineInv s → siteAt h s = .readFrame →
      Engine.step P s d = .next u es → (Edge.mk s d u es).call = some c → c.tid = pid1 → c.nr = 0 →
      AttemptRefinement installed (history (h ++ [⟨s,d,u,es⟩])) := by
  intro h s w d u es c inv mi site step call pid nr
  exact readSuccessor_attempts_core inv site (phase inv mi site step call pid nr).1 call pid nr
    (frame inv mi site step call pid nr)

end ProvableZdr.Gate.Proof.ReadParts
