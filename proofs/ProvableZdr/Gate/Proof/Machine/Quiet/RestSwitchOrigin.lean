import ProvableZdr.Gate.Proof.Machine.Quiet.RestPauseControl
import ProvableZdr.Gate.Proof.Machine.Quiet.RestReturnControl
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ParentProcessor
import ProvableZdr.Gate.Proof.Sub.ParkedPid1.ParkedReturnCall
import ProvableZdr.Gate.Proof.Sub.ParkedPid1.SwitchBackSchedule

namespace ProvableZdr.Gate.Proof.QuietRest
open Spec Spec.Gate LinuxUser LinuxUserProofs Sub.ParkedPid1

/-- A peer edge cannot park a live crypto invocation. Its only task stays in user
mode across every accepted peer decision. -/
private theorem captured_gate {h s w d u es ctx} (inv : Invariant installed h s w)
    (sel : Control.selected s) (other : CryptoBridge.Other pid1 s d)
    (step : Engine.step P s d = .next u es) (parked : ParkedWith u ctx) :
    Control.GateInstruction s := by
  apply (inv.endpoint.refined.machine.control sel).resolve_right
  intro live
  have solo := Sub.ChildExecPath.crypto_solo inv live
  have frame := (solo.interleaving (fun _ _ => False) other step).resolve_right id
  obtain ⟨t, found, user⟩ := (frame.solo solo).user
  obtain ⟨t', lookup, phase⟩ := parked
  cases Option.some.inj (found.symm.trans lookup)
  rw [user] at phase
  cases phase

/-- A completed pause cannot be the source of a parked user context. A PID-1
pause reply stays blocked, and resuming that blocked pause is rejected. -/
private theorem parked_nonpause {h s w d u es c ctx} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (step : Engine.step P s d = .next u es)
    (call : (Edge.mk s d u es).call = some c) (who : c.tid = pid1)
    (parked : ParkedWith u ctx) : c.nr ≠ 34 := by
  intro nr
  rcases Contracts.Attempt.call_cases call with ⟨a,decision,_⟩ | ⟨a,decision⟩
  · change d = .reply a at decision
    subst d
    obtain ⟨ref, found, num, _⟩ := Contracts.Attempt.call_reply rfl call
    revert ref found num
    rw [who]
    intro ref found num _
    have op : Engine.syscallNumber ref.entry.context = 34 := BitVec.eq_of_toNat_eq (num.symm.trans nr)
    have reply := Cleanup.pid1_pause_reply_frame inv.endpoint.pid1Quiet found op
      (inv.endpoint.pid1Process.seccomp ref) a
    cases a with
    | nil =>
      obtain ⟨_, task, accepted, _, kept, blocked, _⟩ := reply
      obtain ⟨rfl, rfl⟩ := Step.Result.next.inj (accepted.symm.trans step)
      obtain ⟨old, row, phase⟩ := parked
      cases Option.some.inj (kept.symm.trans row)
      rw [blocked] at phase
      cases phase
    | cons _ _ => rw [reply] at step; contradiction
  · change d = .resume c.tid a at decision
    rw [who] at decision
    subst d
    obtain ⟨_,task,en,wait,found,blocked,num,_⟩ := Contracts.Attempt.call_resume rfl call
    have op : Engine.syscallNumber en.context = 34 := BitVec.eq_of_toNat_eq (num.symm.trans nr)
    have pause := pid1_pause_wait src.prefixMachine inv task en wait found blocked op
    subst wait
    obtain ⟨_,_,_,_,_,off⟩ := Files.resumed_blocked_task step
    rw [Cleanup.pid1_pause_reject_resume a found blocked off (src.machine.pid1.pid1Quiet.not_pending found)] at step
    contradiction

/-- PID 1 switches back to a captured gate instruction or to a non-pause syscall RET.
The capture records the actual saving edge and all intervening parked states. -/
def CapturedGateAt (h : List Edge) (s u old : KernelState) : Prop :=
  ∃ pre first tail, h = pre ++ first :: tail ∧ first.before = old ∧
    Control.GateInstruction old ∧ Machine.ThreadContext.capture u = Machine.ThreadContext.capture old ∧
    Control.selected old ∧ CryptoBridge.Edges pid1 (fun _ _ _ => True) old (first :: tail) s ∧
    (∀ e ∈ tail, ParkedWith e.before (Machine.ThreadContext.capture u)) ∧
    ∀ e ∈ first :: tail, CryptoBridge.Other pid1 e.before e.decision ∧
      ParkedWith e.after (Machine.ThreadContext.capture u)

theorem switchIn_origin {h s w u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (off : s.external.current ≠ some pid1) (step : Engine.step P s (.schedule pid1) = .next u es) :
    (∃ old, CapturedGateAt h s u old) ∨ u.RIP.toNat ∈ ordinaryRets := by
  obtain ⟨t, ctx, found, parked, restored, _⟩ := switchIn_restoresUser src.machine off step
  have capture : Machine.ThreadContext.capture u = ctx := congrArg Machine.ThreadContext.capture restored
  obtain ⟨pre, first, tail, v, split, archive, origin, path, peers, before⟩ :=
    parkedInterval_of_source inv src ctx ⟨t, found, parked⟩
  rcases origin with ⟨selected, saved⟩ | ⟨task, entry, value, was, carries, measured, complete⟩
  · have accepted := reached_edge_step (e := first) inv.reached (by simp [split])
    obtain ⟨other, held⟩ := peers first (List.mem_cons_self : first ∈ first :: tail)
    have gate := captured_gate archive selected other accepted held
    exact .inl ⟨first.before,pre,first,tail,split,rfl,gate,capture.trans saved,selected,path,
      capture ▸ before,capture ▸ peers⟩
  · have accepted := reached_edge_step (e := first) inv.reached (by simp [split])
    have held := (peers first List.mem_cons_self).2
    have returned := parked_return_call archive (src.earlier split) was carries accepted (complete ▸ held)
    have nr := parked_nonpause archive (src.earlier split) accepted returned rfl held
    have ip : u.RIP = entry.returnPoint.rip :=
      (congrArg Machine.ThreadContext.RIP capture).trans (complete ▸ Census.syscallComplete_rip entry value)
    exact .inr (ip ▸ measured_ret measured nr)

end ProvableZdr.Gate.Proof.QuietRest
