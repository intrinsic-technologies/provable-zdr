import ProvableZdr.Gate.Proof.Network
import ProvableZdr.Gate.Contracts.Launch.Sleep

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser

private theorem wake_at_deadline (s : Session) {k i atTime f}
    (phase : s.phase = .waitingToReply k i atTime f) :
    (step s (.wake atTime)).phase =
      .sending f (if i+1 == 2^64 then .paused else .ready k (i+1)) := by
  obtain ⟨life, ph, bytes, actions⟩ := s
  cases phase
  simp! only [step, Nat.lt_irrefl, ↓reduceIte]
  rfl

/-- The return from the release timer changes exactly the reference session
and the active attempt's release marker. -/
theorem observed_release_state {s u : KernelState} {answers : List Syscalls.Answer} (a : Monitor)
    {task entry timer} (found : s.external.task? pid1 = some task)
    (blocked : task.phase = .blocked entry (.sleep timer))
    {args : Syscalls.RawArguments}
    (call : (Edge.mk s (.resume pid1 answers) u []).call = some ⟨pid1,230,args,some 0⟩)
    (clock : args.arg1 = 1) (absolute : args.arg2 = 1)
    (same : u.external.drivers.nsmRequests = s.external.drivers.nsmRequests)
    {idx q t killAt due k n f} (active : a.active = some idx) (attempt : a.attempts[idx]? = some q)
    (start : q.t = some t) (deadlines : requestDeadlines t a.session.lifetimeMs = some (killAt,due))
    (requested : timespec s args.arg3 = some due) (waiting : a.session.phase = .waitingToReply k n due f) :
    observe installed a ⟨s,.resume pid1 answers,u,[]⟩ =
      {a with
        session := step a.session (.wake due)
        attempts := a.attempts.modify idx (fun x => {x with releaseSleep := true})} := by
  let e := Edge.mk s (.resume pid1 answers) u []
  have ns := nsm_silent (e := e) same
  have noFile : e.callFile ⟨pid1,230,args,some 0⟩ = none := by
    simp [e, Edge.callFile, found, Task.heldWait, blocked, Wait.references, bind, Option.bind]
  dsimp only [e] at ns noFile
  let attempts := a.attempts.modify idx (fun x => {x with releaseSleep := true})
  have phase := wake_at_deadline a.session waiting
  have run : observe installed a ⟨s,.resume pid1 answers,u,[]⟩ =
      {a with session := step a.session (.wake due), attempts} := by
    unfold observe
    simp only [call, ns, noFile, List.filterMap_nil, List.forIn'_nil, List.isEmpty_nil, active, attempt,
      waiting, Id.run, pure, bind, forIn, Option.bind_some, Option.bind_none, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte]
    simp
    conv => lhs; whnf
    simp only [start, deadlines, requested, clock, absolute, waiting, bne_self_eq_false,
      Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    simp only [show ((0 : Int) == -4) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    conv =>
      lhs
      arg 1
      arg 1
      whnf
      rw [active]
    let b := {a with attempts}
    change (let sess := step b.session (.wake due)
            let updated := {b with session := sess}
            (match b.session.phase with
              | .sending .. => _
              | _ => _) : Monitor) = _
    have oldPhase : b.session.phase = .waitingToReply k n due f := waiting
    rw [oldPhase]
    change (match (step b.session (.wake due)).phase with
      | .starting .. => _
      | _ => _) = _
    rw [show (step b.session (.wake due)).phase = _ from phase]
    rfl
  exact run

/-- On a successful return of the absolute sleep the observer marks the attempt
and schedules the frame retained in its waiting phase. -/
theorem observed_release_wake {s u : KernelState} {answers : List Syscalls.Answer} (a : Monitor)
    {task entry timer} (found : s.external.task? pid1 = some task)
    (blocked : task.phase = .blocked entry (.sleep timer))
    {args : Syscalls.RawArguments}
    (call : (Edge.mk s (.resume pid1 answers) u []).call = some ⟨pid1,230,args,some 0⟩)
    (clock : args.arg1 = 1) (absolute : args.arg2 = 1)
    (same : u.external.drivers.nsmRequests = s.external.drivers.nsmRequests)
    {idx q t killAt due k n f} (active : a.active = some idx) (attempt : a.attempts[idx]? = some q)
    (start : q.t = some t) (deadlines : requestDeadlines t a.session.lifetimeMs = some (killAt,due))
    (requested : timespec s args.arg3 = some due) (waiting : a.session.phase = .waitingToReply k n due f) :
    let after := observe installed a ⟨s,.resume pid1 answers,u,[]⟩
    after.session.phase = .sending f (if n+1 == 2^64 then .paused else .ready k (n+1)) ∧
      after.attempts[idx]? = some {q with releaseSleep := true} ∧ after.valid = a.valid := by
  dsimp only
  rw [observed_release_state a found blocked call clock absolute same active attempt start deadlines requested waiting]
  exact ⟨wake_at_deadline a.session waiting,by simp [Array.getElem?_modify,attempt],rfl⟩

end ProvableZdr.Gate.Contracts.Wire
