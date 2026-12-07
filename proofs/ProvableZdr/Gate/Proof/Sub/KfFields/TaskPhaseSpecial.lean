import ProvableZdr.Gate.Proof.Sub.KfFields.TaskPhaseExit
import ProvableZdr.Gate.Proof.Sub.KfFields.ParentRawExec
import ProvableZdr.Gate.Proof.Machine.ProcessExec

namespace ProvableZdr.Gate.Proof.Sub.KfFields.TaskPhases
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls KernelFrame Walk

theorem fork {k u tid} (old : Peers tid k) (frame : ForkRows.Frame k u) : Peers tid u := by
  cases frame with
  | unchanged => exact old
  | allocated _ _ _ _ rows =>
    intro q away t row
    rw [rows.task?_eq] at row
    split at row
    · cases row
      obtain ⟨ctx,parked⟩ := rows.parked
      rw [parked]; trivial
    · split at row
      · obtain ⟨v,was,rfl⟩ := Option.map_eq_some_iff.mp row
        exact old q away v was
      · exact old q away t row

theorem exec {s : KernelState} {tid answers r} (mi : MachineInv s) (old : Peers tid s.external)
    (call : KernelData.PendingSyscall s.external tid) (nr : Engine.syscallNumber call.entry.context = 59)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) : Peers tid r.kernel := by
  obtain ⟨child,facts⟩ := mi.procs
  obtain ⟨_,row,phase⟩ := pendingSyscall_lookup call
  have away : tid ≠ pid1 := by
    rintro rfl
    obtain ⟨_,_,regs⟩ := mi.pid1Ctx.pending row phase
    have allowed := regs.1.allowed
    rw [nr] at allowed
    exact absurd allowed (by decide)
  have actor := (facts.domain.task tid (Std.TreeMap.mem_iff_isSome_getElem?.mpr
    (Option.isSome_of_eq_some row))).resolve_left away
  have result := Procs.ExecCall.dispatchResult mi facts call nr ran
  have domain : ProcessDomain r.kernel child := by
    generalize r.kernel = after, r.outcome = outcome at result ⊢
    cases result with
    | returns _ h | executes _ _ h => exact h.facts.domain
    | exits h => exact h.domain
  have same := ParentRaw.execve mi call away nr ran
  intro q off t hit
  rcases domain.task q (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some hit)) with rfl | isChild
  · change (r.kernel.task? pid1).map Task.phase = (s.external.task? pid1).map Task.phase at same
    rw [hit,Option.map_some] at same
    obtain ⟨before,found,eq⟩ := Option.map_eq_some_iff.mp same.symm
    exact eq ▸ old pid1 away.symm before found
  · exact (off (Option.some.inj (isChild.trans actor.symm))).elim

theorem blocked_empty {s : KernelState} {tid answers r} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (common : (Engine.syscallNumber call.entry.context).toNat ∈ closedReplyNumbers → Handled s.external r.kernel)
    (blocked : r.outcome = .blocked) : r.kernel.pendingExecs.isEmpty = true := by
  have census : ∀ n ∈ childReplyNumbers, n ∈ closedReplyNumbers ∨ n ∈ [2,33,41,57,158,293] ∨ n = 59 ∨ n = 231 := by decide
  rcases census _ (pending_census mi call) with closed | returns | exec | exit
  · exact (common closed).replied.files.execs mi.childCalls.gate.noExec
  · have which : ∃ f, catalog.lookup (Engine.syscallNumber call.entry.context) = some (Handler.returning f) := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at returns
      rcases returns with n | n | n | n | n | n
      all_goals first
        | rw [BitVec.eq_of_toNat_eq (y := 2#64) n]; exact ⟨_,rfl⟩
        | rw [BitVec.eq_of_toNat_eq (y := 33#64) n]; exact ⟨_,rfl⟩
        | rw [BitVec.eq_of_toNat_eq (y := 41#64) n]; exact ⟨_,rfl⟩
        | rw [BitVec.eq_of_toNat_eq (y := 57#64) n]; exact ⟨_,rfl⟩
        | rw [BitVec.eq_of_toNat_eq (y := 158#64) n]; exact ⟨_,rfl⟩
        | rw [BitVec.eq_of_toNat_eq (y := 293#64) n]; exact ⟨_,rfl⟩
    obtain ⟨_,lookup⟩ := which
    obtain ⟨_,_,_,_,_,ret,_,_⟩ := Files.dispatch_return lookup ran
    cases blocked.symm.trans ret
  · obtain ⟨_,facts⟩ := mi.procs
    have out := Procs.ExecCall.dispatchResult mi facts call (BitVec.eq_of_toNat_eq exec) ran
    rw [blocked] at out; cases out
  · obtain ⟨_,facts⟩ := mi.procs
    have out := (Procs.ExitGroupCall.dispatchResult mi facts call (BitVec.eq_of_toNat_eq exit) ran).1
    cases blocked.symm.trans out

theorem advance {s : KernelState} {tid task work answers r} (mi : MachineInv s)
    (current : s.external.current = some tid) (found : s.external.task? tid = some task)
    (phase : task.phase = .exiting work) (peers : Peers tid s.external)
    (ran : runOutcome s.external answers (advanceExit work) (Engine.cpuInfo P) = .ok r) :
    r.outcome = .exits ∧ Peers tid r.kernel := by
  obtain ⟨child,facts⟩ := mi.procs
  obtain ⟨init,root,_,live,_⟩ := mi.pid1.pid1Process.task
  have away : tid ≠ pid1 := by
    rintro rfl; cases Option.some.inj (found.symm.trans root); simp [Task.exitWork,phase] at live
  obtain ⟨last,action,eq⟩ := runOutcome_ok ran
  rw [eq]
  unfold advanceExit at action
  apply stack_retries (Q := fun out k => out = .exits ∧ Peers tid k) _ action
  intro ctx last out grows body
  have active : Procs.ExitGroupCall.Active child ctx.kernel :=
    grows.induct_state (.of_machine mi facts) (fun _ _ _ _ _ _ prev => prev.grow ..)
  have cur := grows.quiet.current.trans current
  have hit : ctx.kernel.task? tid = some task := by simpa only [KernelData.task?,grows.quiet.tasks] using found
  refine ⟨?_,ExitPhases.stage active cur hit phase away body (peers.phaseFrame (.tables grows.quiet.tasks))⟩
  cases st : work.stage with
  | cleanup => exact (Procs.exit_cleanup_body active.handler.facts cur hit st body).1
  | release => exact (Procs.exit_release_body active.handler active.sockets cur hit phase st body).1
  | notify => exact (Procs.exit_notify_finish active.handler.facts away cur hit st body).1

end ProvableZdr.Gate.Proof.Sub.KfFields.TaskPhases
