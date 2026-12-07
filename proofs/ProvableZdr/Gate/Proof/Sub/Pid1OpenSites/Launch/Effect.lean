import ProvableZdr.Gate.Proof.Engine
import ProvableZdr.Gate.Contracts.Boot.MarkerObservation
import ProvableZdr.Gate.Contracts.Attempt.Private
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.Interface

/-! # The effect of a PID-1 call at the launch site: the static part

The lemmas `launch_call_effect` and `parentCalls` use the history induction (`machineInv_step`,
`effect_edge_facts`), so they lie in `Launch/EffectStep.lean`; this file does not import it.

`launch_call_effect` turns the record `LaunchCall h e` of one reply or resume into the successor
effect with the cursor and the plan unchanged. `parentCalls` then closes `ParentCalls` (the claim
`LaunchParentCalls`) from the two families of records, `PreClockCalls` and `PostForkCalls`.

Nothing here depends on which call the edge completes. The edge emits no socket event and no
NSM request, so the wire state is the old one; PID 1 lands on a wrapper's `ret` or stays inside
a blocking call, so every cut that names a program position is vacuous; the rest is a field of
the record. -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs
open LinuxUser.Syscalls

/-- An edge that reports a call is a step of the calling task. -/
theorem actor_of_call {e : Edge} {c : Call} (call : e.call = some c) : e.actor = some c.tid := by
  unfold Edge.call at call
  unfold Edge.actor
  cases decision : e.decision <;>
    simp only [decision, bind, Option.bind, pure] at call ⊢ <;> try contradiction
  · cases current : e.before.external.current with
    | none => simp [current] at call
    | some tid =>
      cases pending : e.before.external.pendingSyscall? tid with
      | none => simp [current, pending] at call
      | some caller =>
        simp only [current, pending, Option.some.injEq] at call
        rw [← call]
  · rename_i tid answers
    cases task : e.before.external.task? tid with
    | none => simp [task] at call
    | some t =>
      cases phase : t.phase <;> simp only [task, phase, Option.some.injEq, reduceCtorEq] at call
      rw [← call]

/-- A pipe end is no socket. -/
theorem peer_pipe (s : KernelState) {f : OpenFile} {id : PipeId} (pipe : f.target = .pipe id) :
    installed.vsock.peer s f = none := by
  simp [installed, vsockAPI, pipe, KernelData.socketForTarget?, bind, Option.bind]

theorem socketId_pipe {f : OpenFile} {id : PipeId} (pipe : f.target = .pipe id) :
    installed.vsock.socketId f = none := by
  simp [installed, vsockAPI, pipe]

theorem rets_not_sites : ∀ n ∈ wrapperRets, n ∉ ReleasePC.failHeaders ∧
    n ∉ [ReleasePC.readFrame, ReleasePC.attest, ReleasePC.document, ReleasePC.load,
      ReleasePC.weights, ReleasePC.ready, ReleasePC.readyAES, ReleasePC.requestOrEnd,
      ReleasePC.launch, ReleasePC.fork, ReleasePC.noChild, ReleasePC.clock, ReleasePC.replySeal,
      ReleasePC.replyAES, ReleasePC.launchReturn, ReleasePC.cleanup,
      ReleasePC.overflowCleanup] := by decide +kernel

theorem live_away : ∀ n ∈ wrapperSyscalls ++ wrapperRets,
    n ∉ [ReleasePC.launchCall, ReleasePC.replySeal, ReleasePC.replyAES] ∧
    n ∉ ReleasePC.frameWrites ∧ n ≠ ReleasePC.pause := by decide +kernel

theorem ret_away : ∀ n ∈ wrapperRets,
    n ≠ ReleasePC.readFrame ∧ n ≠ 0x4003b0 ∧ n ∉ (0x4000a7 :: ReleasePC.pauseLoop) ∧
    n ∉ [ReleasePC.headerLoop, ReleasePC.headerRead] ∧
    n ∉ [ReleasePC.bodyLoop, ReleasePC.bodyRead] ∧ n ∉ ReleasePC.frameWrites ∧
    ¬ (ReleasePC.recordScrub ≤ n ∧ n ≤ ReleasePC.recordBack) ∧
    n ∉ ReleasePC.killCalls ∧ n ≠ ReleasePC.killSyscall := by decide +kernel

/-- A wrapper's `ret` is no site entry. -/
theorem enterSite_ret {u : KernelState} (ret : Control.selected u → u.RIP.toNat ∈ wrapperRets) :
    enterSite u = none := by
  unfold enterSite
  split
  · rfl
  · next active =>
    have selected : Control.selected u := by
      simpa [Control.selected] using active
    obtain ⟨fail, away⟩ := rets_not_sites _ (ret selected)
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at away
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17⟩ := away
    rw [ite_eq_right fail]
    split <;> first | rfl | contradiction

/-- The site is unchanged by an edge after which PID 1 is at a wrapper's `ret`. -/
theorem siteAt_ret {h : List Edge} {e : Edge}
    (ret : Control.selected e.after → e.after.RIP.toNat ∈ wrapperRets) :
    siteAt (h ++ [e]) e.after = siteAt h e.before := by
  unfold siteAt
  rw [enterSite_ret ret, List.foldl_append]
  rfl

/-- PID 1's own registers after the edge, live or parked, are at a wrapper's `ret`. -/
theorem ParentAfter.scrub {e : Edge} (after : ParentAfter e) {ctx : Machine.ThreadContext}
    (found : Control.scrubContext e.after = some ctx) : ctx.RIP.toNat ∈ wrapperRets := by
  unfold Control.scrubContext at found
  cases lookup : e.after.external.task? pid1 with
  | none => simp [lookup, bind, Option.bind] at found
  | some t =>
    cases phase : t.phase with
    | user =>
      by_cases current : e.after.external.current = some pid1
      · have selected : Control.selected e.after :=
          ⟨current, by simp [lookup, phase, Task.Phase.isUser]⟩
        have eq := (Control.activeContext selected.1 selected.2).symm.trans found
        cases Option.some.inj eq
        exact after.user selected
      · simp [lookup, phase, current, bind, Option.bind, guard, failure, Alternative.failure]
          at found
    | parked kept =>
      simp only [lookup, phase, bind, Option.bind, pure, Option.some.injEq] at found
      exact found ▸ after.parked t kept lookup phase
    | _ => simp [lookup, phase, bind, Option.bind] at found

end ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch
