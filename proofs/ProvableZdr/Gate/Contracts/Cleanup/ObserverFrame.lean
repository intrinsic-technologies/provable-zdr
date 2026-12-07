import ProvableZdr.Gate.Contracts.Cleanup.RetryHistory

namespace ProvableZdr.Gate.Proof.Cleanup
open Spec Spec.Gate LinuxUser

/-- With PID 1 as the actor, an event-free cleanup syscall contributes neither
child output nor an exit. The six cleanup numbers also exclude a socket
creation, a read, and a randomness draw. -/
theorem parent_observation_frame {h : List Edge} {e : Edge}
    (parent : e.actor = some pid1) (empty : e.events = [])
    (nsm : installed.nsm.observe e = ([],[]))
    (allowed : e.call = none ∨ ∃ c, e.call = some c ∧ c.nr ∈ [2,3,34,61,62,230]) :
    rxAt installed (h ++ [e]) = rxAt installed h ∧
    socketHistory installed (history (h ++ [e])) = socketHistory installed (history h) := by
  rcases allowed with no | ⟨c,seen,nr⟩
  · constructor
    · simp [rxAt,received,List.filterMap_append,no,parent,empty,nsm,bind,Option.bind,guard,failure,Alternative.failure]
    · simp [socketHistory,List.foldl_append,no,empty,Id.run]
      rfl
  · have read : c.nr ≠ 0 := by rintro z; simp [z] at nr
    have draw : c.nr ≠ 318 := by rintro z; simp [z] at nr
    have sock : c.nr ≠ 41 := by rintro z; simp [z] at nr
    constructor
    · simp [rxAt,received,List.filterMap_append,seen,read,draw,parent,empty,nsm,bind,Option.bind,guard,failure,Alternative.failure]
    · simp [socketHistory,List.foldl_append,seen,sock,read,empty,Id.run]
      rfl

/-- A failed retry sleep with an ordinary errno resets the same one-second
remainder. It changes no monitor field except the position of the new edge. -/
theorem retry_error_monitor_frame {h : List Edge} {e : Edge} {args n}
    (call : e.call = some ⟨pid1,230,args,some n⟩) (silent : e.events.filterMap installed.vsock.output = [])
    (log : e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests)
    (phase : (monAt installed h).session.phase = .retryTruncate)
    (remaining : (monAt installed h).retryRemaining = 1000000000)
    (clock : args.arg1 = 1) (relative : args.arg2 = 0) (time : timespec e.before args.arg3 = some 1000000000)
    (negative : n < 0) (ordinary : n ≠ -4) :
    monAt installed (h ++ [e]) = {monAt installed h with pos := (monAt installed h).pos + 1} := by
  let a := monAt installed h
  have same : observe installed a e = {a with retryRemaining := 1000000000} := by
    have active : a.session.phase = .retryTruncate := phase
    have left : a.retryRemaining = 1000000000 := remaining
    simp [observe,call,silent,nsm_silent log,active,clock,relative,time,left,
      Int.ne_of_lt negative,ordinary,Id.run,bind,pure,forIn]
  have snoc : monAt installed (h ++ [e]) = {observe installed a e with pos := a.pos+1} := by
    simp [a,monAt,monitor,List.foldl_append]
  rw [snoc,same,← remaining]

end ProvableZdr.Gate.Proof.Cleanup
