import ProvableZdr.Gate.Proof.WriteSiteCases
import ProvableZdr.Gate.Contracts.Wire.ReleaseWake
import ProvableZdr.Gate.Contracts.Reply.EdgeCut

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser Contracts.Wire

/-- Arming the PID 1 sleep leaves the reference session untouched. The
observer consumes the release time only on a completed syscall. -/
theorem release_sleep_arm_silent {h s d u args}
    (call : (Edge.mk s d u []).call = some ⟨pid1,230,args,none⟩)
    (same : u.external.drivers.nsmRequests = s.external.drivers.nsmRequests) : NoEmission h s d u [] := by
  let e := Edge.mk s d u []
  have actor : e.actor = some pid1 := Contracts.Reply.call_actor call
  have silent := nsm_silent (e := e) same
  have empty : e.events = [] := rfl
  have obs : observe installed (monAt installed h) e = monAt installed h := by
    simp [observe,show e.call = _ from call,silent,empty]
  refine ⟨rfl,silent,?_,?_,?_⟩
  · change rxAt installed (h ++ [e]) = rxAt installed h
    simp [rxAt,received,List.filterMap_append,show e.call = _ from call,silent,actor,empty,
      bind,Option.bind,guard,failure,Alternative.failure]
  · change socketHistory installed (history (h ++ [e])) = socketHistory installed (history h)
    unfold socketHistory
    rw [List.foldl_append]
    generalize List.foldl _ _ h = past
    simp only [List.foldl_cons,List.foldl_nil,show e.call = _ from call]
    rfl
  · simp only [monAt,monitor,List.foldl_append,List.foldl_cons,List.foldl_nil]
    exact congrArg (fun a : Monitor => {a with pos := (monAt installed h).pos+1}) obs

/-- An accepted wake at the REP release deadline emits in the site sense:
the monitor moves from waiting to sending even though the event list is empty. -/
theorem release_wake_emits {h s u answers task entry timer args idx q t killAt due k n f}
    (ran : Engine.step P s (.resume pid1 answers) = .next u [])
    (found : s.external.task? pid1 = some task) (blocked : task.phase = .blocked entry (.sleep timer))
    (call : (Edge.mk s (.resume pid1 answers) u []).call = some ⟨pid1,230,args,some 0⟩)
    (clock : args.arg1 = 1) (absolute : args.arg2 = 1) (same : u.external.drivers.nsmRequests = s.external.drivers.nsmRequests)
    (active : (monAt installed h).active = some idx) (attempt : (monAt installed h).attempts[idx]? = some q)
    (start : q.t = some t) (deadlines : requestDeadlines t (monAt installed h).session.lifetimeMs = some (killAt,due))
    (requested : timespec s args.arg3 = some due) (waiting : (monAt installed h).session.phase = .waitingToReply k n due f) :
    Emitting h s (.resume pid1 answers) := by
  let e := Edge.mk s (.resume pid1 answers) u []
  have wake := (observed_release_wake (monAt installed h) found blocked call clock absolute same active attempt
    start deadlines requested waiting).1
  unfold Emitting
  rw [ran]
  intro quiet
  have eq := congrArg (fun mon : Monitor => mon.session.phase) quiet.2.2.2.2
  change (monAt installed (h ++ [e])).session.phase = (monAt installed h).session.phase at eq
  have phase : (monAt installed (h ++ [e])).session.phase = (observe installed (monAt installed h) e).session.phase := by
    simp [monAt,monitor,List.foldl_append]
  rw [phase,wake,waiting] at eq
  cases eq

end ProvableZdr.Gate.Proof
