import ProvableZdr.Gate.Proof.SiteCase
import ProvableZdr.Gate.Proof.Engine

/-!
# When an edge of a child outside `/engine` emits nothing

`child_noEmission` is `ReceiveEndSilent.noEmission_of_silent` for a task other than PID 1, with or
without a completed call: the five conditions of `SiteCase.NoEmission` from facts about the one
edge. The request monitor leaves a child's call alone when the active attempt's child is the
caller, the call is not `kill`, and a `write` is the one-byte marker.
-/

namespace ProvableZdr.Gate.Proof.Sub.ExecIsolation
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs.EngineProjection

/-- The caller of a completed or resumed call is the edge's actor. -/
theorem call_actor {s u : KernelState} {d : Decision} {es : List Event} {c : Call}
    (call : (Edge.mk s d u es).call = some c) : actor s d = some c.tid := by
  cases d <;> simp only [Edge.call] at call <;> try contradiction
  case reply answers =>
    cases cur : s.external.current with
    | none => simp [cur] at call
    | some tid =>
      cases pend : s.external.pendingSyscall? tid with
      | none => simp [cur, pend] at call
      | some caller =>
        simp only [cur, pend, bind, Option.bind, pure, Option.some.injEq] at call
        subst c
        exact cur
  case resume tid answers =>
    cases found : s.external.task? tid with
    | none => simp [found] at call
    | some task =>
      cases ph : task.phase <;>
        simp only [found, ph, bind, Option.bind, pure, Option.some.injEq] at call <;>
        try contradiction
      case blocked _ _ =>
        subst c
        rfl

/-- What the request monitor needs of a child's call: it is not `socket` or `kill`, the active
attempt's child is the caller, and a `write` or `writev` is one byte to the marker pipe. -/
def ChildCallQuiet (h : List Edge) (e : Edge) (c : Call) : Prop :=
  c.nr ≠ 41 ∧ c.nr ≠ 62 ∧ ∃ i q, (monAt installed h).active = some i ∧
    (monAt installed h).attempts[i]? = some q ∧ q.child = some c.tid ∧
    ((c.nr = 1 ∨ c.nr = 20) → ∃ f p, e.callFile c = some f ∧ f.target = .pipe p ∧
      q.pipes[2]? = some p ∧ c.args.arg3 = 1)

/-- The monitor leaves alone an edge of a task other than PID 1 outside `/engine` that has no
socket output and keeps the NSM log, when its call, if any, is `ChildCallQuiet`. -/
theorem child_observe {h : List Edge} {s u : KernelState} {d : Decision} {es : List Event}
    {tid : Tid} (valid : (monAt installed h).valid = true) (act : actor s d = some tid)
    (other : tid ≠ pid1) (gate : engineTurn s d = false)
    (out : es.filterMap installed.vsock.output = [])
    (log : u.external.drivers.nsmRequests = s.external.drivers.nsmRequests)
    (call : ∀ c, (Edge.mk s d u es).call = some c → ChildCallQuiet h ⟨s, d, u, es⟩ c) :
    observe installed (monAt installed h) ⟨s, d, u, es⟩ = monAt installed h := by
  let e := Edge.mk s d u es
  have ns : installed.nsm.observe e = ([], []) := nsm_silent (e := e) log
  have silent : e.events.filterMap installed.vsock.output = [] := out
  have who : ∀ c, e.call = some c → c.tid = tid := fun c hc =>
    Option.some.inj ((call_actor hc).symm.trans act)
  have outside : (((e.before.external.task? tid).bind (fun t => e.before.external.space? t.space)).bind
      (·.executable) == some 4) = false := by
    have turn := gate
    simp [engineTurn, act, other] at turn
    simpa using turn
  have same : observe installed (monAt installed h) e = monAt installed h := by
    cases hc : e.call with
    | none => simp [observe, hc, ns, silent, Id.run, bind, pure, forIn]
    | some c =>
      obtain rfl := who c hc
      obtain ⟨_, kill, i, q, active, row, kid, write⟩ := call c hc
      by_cases wr : c.nr = 1 ∨ c.nr = 20
      · obtain ⟨f, p, file, target, marker, one⟩ := write wr
        have file' : e.callFile c = some f := file
        generalize monAt installed h = a at active row valid ⊢
        rcases wr with n | n <;>
          simp [observe, hc, ns, silent, Id.run, bind, pure, forIn, other, active, row, kid,
            n, file', target, marker, one, outside, valid] <;>
          (cases a; simp_all)
      · have n1 : c.nr ≠ 1 := fun eq => wr (.inl eq)
        have n20 : c.nr ≠ 20 := fun eq => wr (.inr eq)
        simp [observe, hc, ns, silent, Id.run, bind, pure, forIn, other, kill, active, row, kid,
          n1, n20]
  exact same

/-- An edge of a task other than PID 1 outside `/engine` emits nothing when it has no socket
output, keeps the NSM log, publishes no exit, does not grow the pipe at the task's descriptor 1,
and its call, if any, is one the monitor leaves alone. -/
theorem child_noEmission {h : List Edge} {s u : KernelState} {d : Decision} {es : List Event}
    {tid : Tid} (valid : (monAt installed h).valid = true) (act : actor s d = some tid)
    (other : tid ≠ pid1) (gate : engineTurn s d = false)
    (out : es.filterMap installed.vsock.output = [])
    (log : u.external.drivers.nsmRequests = s.external.drivers.nsmRequests)
    (exits : ∀ pid st, Event.exit pid st ∉ es)
    (stdout : ∀ f id, descriptorFile? s tid 1 = some f → f.target = .pipe id →
      (Llama2c.pipeBytes u id).length ≤ (Llama2c.pipeBytes s id).length)
    (call : ∀ c, (Edge.mk s d u es).call = some c → ChildCallQuiet h ⟨s, d, u, es⟩ c) :
    NoEmission h s d u es := by
  let e := Edge.mk s d u es
  have ns : installed.nsm.observe e = ([], []) := nsm_silent (e := e) log
  have silent : e.events.filterMap installed.vsock.output = [] := out
  have hact : e.actor = some tid := act
  have who : ∀ c, e.call = some c → c.tid = tid := fun c hc =>
    Option.some.inj ((call_actor hc).symm.trans act)
  have outside : (((e.before.external.task? tid).bind (fun t => e.before.external.space? t.space)).bind
      (·.executable) == some 4) = false := by
    have turn := gate
    simp [engineTurn, act, other] at turn
    simpa using turn
  have same : observe installed (monAt installed h) e = monAt installed h :=
    child_observe valid act other gate out log call
  refine ⟨out, ns, ?_, ?_, ?_⟩
  · have hact' : (Edge.mk s d u es).actor = some tid := act
    have ns' : installed.nsm.observe (Edge.mk s d u es) = ([], []) := ns
    have still : ∀ f id, descriptorFile? s tid 1 = some f → f.target = .pipe id →
        ¬(Llama2c.pipeBytes s id).length < (Llama2c.pipeBytes u id).length :=
      fun f id fd tg => Nat.not_lt.mpr (stdout f id fd tg)
    have caller : ∀ c, (Edge.mk s d u es).call = some c → c.tid ≠ pid1 := fun c hc => by
      rw [who c hc]; exact other
    cases hc : (Edge.mk s d u es).call with
    | none =>
      cases fd : descriptorFile? s tid 1 with
      | none =>
        simp [rxAt, received, List.filterMap_append, hc, hact', ns', fd, bind, Option.bind, guard,
          failure, Alternative.failure, other]
        intro a mem
        cases a <;> first | rfl | exact absurd mem (exits _ _)
      | some f =>
        cases tg : f.target with
        | pipe id =>
          simp [rxAt, received, List.filterMap_append, hc, hact', ns', fd, tg, still f id fd tg,
            bind, Option.bind, guard, failure, Alternative.failure, other]
          intro a mem
          cases a <;> first | rfl | exact absurd mem (exits _ _)
        | _ =>
          simp [rxAt, received, List.filterMap_append, hc, hact', ns', fd, tg, bind, Option.bind,
            guard, failure, Alternative.failure, other]
          intro a mem
          cases a <;> first | rfl | exact absurd mem (exits _ _)
    | some c =>
      have notInit := caller c hc
      cases fd : descriptorFile? s tid 1 with
      | none =>
        simp [rxAt, received, List.filterMap_append, hc, hact', ns', fd, bind, Option.bind, guard,
          failure, Alternative.failure, other, notInit]
        intro a mem
        cases a <;> first | rfl | exact absurd mem (exits _ _)
      | some f =>
        cases tg : f.target with
        | pipe id =>
          simp [rxAt, received, List.filterMap_append, hc, hact', ns', fd, tg, still f id fd tg,
            bind, Option.bind, guard, failure, Alternative.failure, other, notInit]
          intro a mem
          cases a <;> first | rfl | exact absurd mem (exits _ _)
        | _ =>
          simp [rxAt, received, List.filterMap_append, hc, hact', ns', fd, tg, bind, Option.bind,
            guard, failure, Alternative.failure, other, notInit]
          intro a mem
          cases a <;> first | rfl | exact absurd mem (exits _ _)
  · cases hc : e.call with
    | none => simp [socketHistory, List.foldl_append, hc, silent, Id.run, e] <;> rfl
    | some c =>
      have socket := (call c hc).1
      have caller : c.tid ≠ pid1 := by rw [who c hc]; exact other
      simp [socketHistory, List.foldl_append, hc, socket, caller, silent, Id.run, e] <;> rfl
  · have fold : monAt installed (h ++ [e]) =
        {observe installed (monAt installed h) e with pos := (monAt installed h).pos + 1} := by
      simp only [monAt, monitor, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change monAt installed (h ++ [e]) = _
    rw [fold, same]

end ProvableZdr.Gate.Proof.Sub.ExecIsolation
