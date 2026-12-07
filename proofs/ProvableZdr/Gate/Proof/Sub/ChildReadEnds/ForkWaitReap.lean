import ProvableZdr.Gate.Proof.Machine.Extra.Wait4HistoryEdges
import ProvableZdr.Gate.Proof.Machine.Extra.Wait4HistoryDevices
import ProvableZdr.Gate.Proof.Machine.Extra.Wait4HistoryTransfer
import ProvableZdr.Gate.Proof.Machine.Extra.Wait4HistoryExec
import ProvableZdr.Gate.Proof.Machine.Extra.Wait4HistoryGroupExit
import ProvableZdr.Gate.Proof.Machine.Extra.Wait4HistoryKill
import ProvableZdr.Gate.Proof.Sub.ChildReadEnds.ForkWaitLifetime
import ProvableZdr.Gate.Proof.Sub.ChildReadEnds.WaitArgument
import ProvableZdr.Gate.Proof.Sub.MTruncate.WaitGone
import ProvableZdr.Gate.Proof.Sub.MTruncate.SlotInv

namespace ProvableZdr.Gate.Proof.Sub.ChildReadEnds
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Extra.KernelStop Kept
open LinuxUser.Machine

/-- Assemble the handler cases below the history induction. -/
private theorem handlers : Wait4Handler.All := by
  intro h s w tid a r inv mi sig call ran
  let n := (Engine.syscallNumber call.entry.context).toNat
  have sites : ∀ n ∈ childReplyNumbers,
      n ∈ [2,8,34,117,119,158,218] ∨ n ∈ [9,10,11,12,16,228,302,318] ∨ n ∈ [3,33] ∨
      n ∈ [41,42,57,61,230,293] ∨ n ∈ [0,1,19,20] ∨ n = 59 ∨ n = 62 ∨ n = 231 := by decide
  rcases sites n (KernelFrame.pending_census mi call) with admin | vm | fd | devices | io | exec | kill | exiting
  · exact Wait4Handler.admin mi call admin ran
  · exact Wait4Handler.memory mi call vm ran
  · exact Wait4Handler.descriptors mi call fd ran
  · exact Wait4Handler.devices mi call devices ran
  · exact Wait4Handler.TransferRows.transfer mi call io ran
  · exact Wait4Handler.ExecImage.dispatch mi call (BitVec.eq_of_toNat_eq exec) ran
  · exact Wait4Handler.SignalKill.dispatch inv mi call (BitVec.eq_of_toNat_eq kill) ran
  · exact Wait4Handler.GroupExit.dispatch mi sig call (BitVec.eq_of_toNat_eq exiting) ran

private theorem visible_released {u : KernelState} {ctx}
    (seen : Control.scrubContext u = some ctx) :
    ∃ t, u.external.task? pid1 = some t ∧ entryOf t.phase = none := by
  cases row : u.external.task? pid1 with
  | none => simp [Control.scrubContext, row, bind, Option.bind] at seen
  | some t =>
    refine ⟨t, rfl, ?_⟩
    cases phase : t.phase <;> first | rfl | simp [Control.scrubContext, row, phase, bind, Option.bind] at seen

/-- Completing an exact PID-1 wait on the tracked PID removes its task,
including when the status copy fails after collection. -/
theorem returnedWaitRemoves {h s w d u es c tid} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (step : Engine.step P s d = .next u es)
    (call : (Edge.mk s d u es).call = some c) (who : c.tid = pid1) (nr : c.nr = 61)
    (finished : c.result.isSome = true) (arg : c.args.arg1 = BitVec.ofNat 64 tid.val)
    (out : outstandingChild h = some tid) : u.external.task? tid = none := by
  obtain ⟨lo, hi, _⟩ := ChildFds.engine_fork_origin inv out
  have other : tid ≠ pid1 := fun eq => by have one : tid.val = 1 := congrArg Tid.val eq; omega
  rcases Contracts.Attempt.call_cases call with ⟨a, dec, _⟩ | ⟨a, dec⟩
  · change d = .reply a at dec
    subst d
    exact MTruncate.alone_task (MTruncate.reply_wait_alone inv src.machine step call who nr finished arg out) other
  · rw [who] at dec
    change d = .resume pid1 a at dec
    subst d
    obtain ⟨_, task, entry, wait, row, phase, n, args, _⟩ := Contracts.Attempt.call_resume
      (e := ⟨s,.resume pid1 a,u,es⟩) rfl call
    have n61 : Engine.syscallNumber entry.context = 61 := BitVec.eq_of_toNat_eq (n.symm.trans nr)
    obtain ⟨target, addr, usage, rfl⟩ := src.extra.stop.child_of_blocked_wait4 row phase n61
    obtain ⟨wargs, _⟩ := src.extra.stop.blocked pid1 task entry _ row phase (.inl rfl)
    obtain ⟨_, _, _, _, zero, _, child, _, _, width, which⟩ := wargs
    have first : (Engine.syscallArguments entry.context).arg1 = BitVec.ofNat 64 tid.val := by
      rw [← args]; exact arg
    rw [first] at width
    have small : tid.val < 2 ^ 32 := by unfold pidMaxLimit at hi; omega
    have same : child.val = tid.val := by
      rw [← width]
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
    have eq : child = tid := by cases child; cases tid; simp_all
    subst eq zero
    rcases which with rfl | rfl
    · exact MTruncate.alone_task (MTruncate.resume_wait_alone inv src.machine step call finished row phase out) other
    · exact ((wait4_history_of_handlers handlers inv src).2 task entry addr 0 row phase).elim

/-- A wait4 invocation that exposes PID 1's continuation removed the tracked
child. This includes an error copying the status after the physical reap. -/
theorem waitReapBoundary : WaitReapBoundary := by
  intro h s w tid d u es ctx inv src out step returned
  obtain ⟨seen, t, en, found, saved, num⟩ := returned
  obtain ⟨next, now, released⟩ := visible_released seen
  have current : entryOf t.phase = some en := by
    rcases saved with ph | ⟨_, ph⟩ | ⟨_, ph⟩ <;> rw [ph] <;> rfl
  obtain ⟨c, call, who, nr, finished⟩ :=
    wait4_release_of_handlers handlers ⟨s,d,u,es⟩ inv src step t en found current num next now released
  have argv : c.args = Engine.syscallArguments en.context := by
    obtain ⟨old, a, hit, carried, _, args, _⟩ := MTruncate.pid1_record_entry call who
    cases Option.some.inj (found.symm.trans hit)
    exact MTruncate.carries_unique carried saved ▸ args
  obtain ⟨pc, ret, regs, _, _⟩ := Pid1Stack.measured_of_carries src.machine found saved
  have number : (Engine.syscallNumber en.context).toNat = 61 := by rw [num]; rfl
  have measured : ∀ r ∈ Coverage.syscallRows, r.2 = 61 → r.1 = 0x400270 := by decide
  have atSite : pc = (0x400270 : BitVec 64) := BitVec.eq_of_toNat_eq (measured _ regs.row number)
  have issue : (Pid1Prov.savedIssueContext en).RIP.toNat = 0x400270 := by
    change (en.returnPoint.rip - 2).toNat = _
    rw [ret, atSite]; decide
  have address := WaitArgument.argument inv src out (.inr ⟨t,en,found,saved,rfl⟩) issue
  have arg : c.args.arg1 = BitVec.ofNat 64 tid.val := by rw [argv]; exact address
  exact returnedWaitRemoves inv src step call who nr finished arg out

theorem pid1ChildWaits_of_cleanupBranch (cleanup : CleanupNonzeroBranch) : Pid1ChildWaits :=
  pid1ChildWaits_of_boundaries cleanup waitReapBoundary

end ProvableZdr.Gate.Proof.Sub.ChildReadEnds
