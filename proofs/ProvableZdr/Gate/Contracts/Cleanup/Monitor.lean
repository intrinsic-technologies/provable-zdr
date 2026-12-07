import ProvableZdr.Spec.Gate.Observation

namespace ProvableZdr.Gate.Proof.Cleanup
open Spec Spec.Gate LinuxUser

/-- The reference observer when a retry timer completes. Its next required
operation is truncation, with the same pending bytes and request bookkeeping. -/
theorem observe_retry_wake {model : Model} {a : Monitor} {e : Edge} {args : Syscalls.RawArguments}
    (phase : a.session.phase = .retryTruncate)
    (stream : e.events.filterMap model.vsock.output = []) (nsm : model.nsm.observe e = ([],[]))
    (call : e.call = some ⟨pid1,230,args,some 0⟩)
    (clock : args.arg1 = 1) (relative : args.arg2 = 0)
    (time : timespec e.before args.arg3 = some a.retryRemaining) :
    observe model a e =
      {a with session := {a.session with
        phase := .truncating, actions := a.session.actions.push .truncateModel}} := by
  rcases a with ⟨⟨life, ph, bytes, acts⟩, active, attempts, pos, sent, file, attempted, remaining, killed, valid⟩
  dsimp only at phase time
  subst ph
  simp [observe, call, stream, nsm, clock, relative, time, Id.run, bind, pure, forIn]
  rfl

/-- An open failure other than ENOENT starts the one-second retry. No request
accounting or pending bytes change. -/
theorem observe_truncate_retry {model : Model} {a : Monitor} {e : Edge}
    {args : Syscalls.RawArguments} {n : Int} (phase : a.session.phase = .truncating)
    (stream : e.events.filterMap model.vsock.output = []) (nsm : model.nsm.observe e = ([],[]))
    (call : e.call = some ⟨pid1,2,args,some n⟩) (flags : args.arg2 = 0x80201)
    (name : memory e.before pid1 args.arg1.toNat 3 = some ("/m".toUTF8.push 0))
    (failed : n < 0) (retry : n ≠ -2) : observe model a e =
      {a with
        truncateAttempted := true, retryRemaining := 1000000000,
        session := {a.session with phase := .retryTruncate, actions := a.session.actions.push (.sleepFor 1000)}} := by
  rcases a with ⟨⟨life, ph, bytes, acts⟩, active, attempts, pos, sent, file, attempted, remaining, killed, valid⟩
  dsimp only at phase
  subst ph
  simp [observe, call, stream, nsm, flags, name, failed, retry, Int.not_le.mpr failed, Id.run, bind, pure, forIn]
  rfl

/-- The successful and ENOENT arms perform the same terminal transition. A
successful open must actually have made inode 7 zero-length. -/
theorem observe_truncate_finished {model : Model} {a : Monitor} {e : Edge}
    {args : Syscalls.RawArguments} {n : Int} (phase : a.session.phase = .truncating)
    (stream : e.events.filterMap model.vsock.output = []) (nsm : model.nsm.observe e = ([],[]))
    (call : e.call = some ⟨pid1,2,args,some n⟩) (flags : args.arg2 = 0x80201)
    (name : memory e.before pid1 args.arg1.toNat 3 = some ("/m".toUTF8.push 0))
    (finished : n = -2 ∨ (0 ≤ n ∧ ∃ pages,
      e.after.external.fileSystem.contents.get? 7 = some (.known 0 pages))) :
    observe model a e = {a with
      truncateAttempted := true, retryRemaining := 1000000000,
      session := {a.session with phase := .paused, actions := (a.session.actions.push .wipe).push .pause}} := by
  rcases a with ⟨⟨life, ph, bytes, acts⟩, active, attempts, pos, sent, file, attempted, remaining, killed, valid⟩
  dsimp only at phase
  subst ph
  rcases finished with rfl | ⟨ok,pages,zero⟩
  · simp [observe, call, stream, nsm, flags, name, Id.run, bind, pure, forIn]
    rfl
  · simp only [Std.TreeMap.get?_eq_getElem?] at zero
    simp [observe, call, stream, nsm, flags, name, ok, zero, Id.run, bind, pure, forIn]
    rfl

/-- The exact monitor guard on a blocked PID 1 pause, including boot failures
before the model file ever existed. -/
theorem observe_pause_valid_iff {model : Model} {a : Monitor} {e : Edge}
    {args : Syscalls.RawArguments} (stream : e.events.filterMap model.vsock.output = [])
    (nsm : model.nsm.observe e = ([],[])) (call : e.call = some ⟨pid1,34,args,none⟩) :
    (observe model a e).valid = true ↔ a.valid = true ∧
      (e.before.external.fileSystem.contents.get? 7 = none ∨
        (a.truncateAttempted = true ∧ a.session.phase = .paused)) := by
  cases content : e.before.external.fileSystem.contents.get? 7 <;>
    simp only [Std.TreeMap.get?_eq_getElem?] at content <;>
    cases phase : a.session.phase <;> cases attempted : a.truncateAttempted <;>
    simp [observe,call,stream,nsm,content,phase,attempted,Id.run,bind,pure,forIn]

end ProvableZdr.Gate.Proof.Cleanup
