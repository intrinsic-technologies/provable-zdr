import ProvableZdr.Gate.Proof.Machine.ProcessWaitScan
import ProvableZdr.Gate.Proof.Machine.Fields.ProcsRetryReap

namespace ProvableZdr.Gate.Proof.Procs.WaitCall
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls Walk

private abbrev Calling (child : Option Tid) (tid : Tid) (task : Task) (k : KernelData) :=
  HandlerState child k ∧ k.current = some tid ∧ k.task? tid = some task

private theorem body {tid task entry} (child : Option Tid) (phase : task.phase = .syscall entry)
    (target status usage nohang) :
    Execs.Outcomes (Calling child tid task) (HandlerResult child)
      ((privconst% LinuxUser.Syscalls.Wait4 LinuxUser.Syscalls.Wait4.doWait) target status usage nohang) := by
  rintro ctx last out ⟨h, current, found⟩ ran
  cases scan ran with
  | unchanged value same => exact .returned value (same ▸ h)
  | parked blocked => exact Handles.blocking (.child target status usage) trivial (fun _ _ => rfl) h blocked
  | reaped value caller pid g total row hit parent dead memory =>
    have eq : caller = task := Option.some.inj (row.symm.trans (by
      simpa only [KernelData.currentTask?, current, Option.bind_some] using found))
    subst caller
    exact .returned value ((Retry.reap_account_state h found phase hit dead
      (nonInit h.facts.initParent hit parent) total).memory memory)

private theorem execute {tid task entry} (child : Option Tid) (phase : task.phase = .syscall entry)
    (raw : RawArguments) : Execs.Outcomes (Calling child tid task) (HandlerResult child) (Wait4.execute raw) := by
  unfold Wait4.execute
  repeat' (try dsimp only) <;> (try simp only [pure_bind]) <;> first
    | with_reducible exact body child phase ..
    | with_reducible apply Execs.Outcomes.ret (fun _ h => .returned _ h.1)
    | with_reducible apply Execs.Outcomes.stop_bind
    | with_reducible apply Execs.Outcomes.stop
    | split

/-- A wait4 reply can return immediately, park the caller, or collect a non-init zombie
before the status and rusage copies. The accounting update survives a failed copy. -/
theorem completed {s u : KernelState} {child tid answers r es}
    (mi : MachineInv s) (old : Facts s.external child) (call : KernelData.PendingSyscall s.external tid)
    (number : Engine.syscallNumber call.entry.context = 61)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) : Facts u.external child := by
  have phase := (Contracts.Attempt.ref_task call).2.1
  rw [number] at ran
  apply HandlerResult.complete _ done_
  apply Handles.dispatchAt (handler := fun a => growingStacks (Wait4.execute a)) rfl _ ran
  intro out mid took
  refine Walk.retry_exit (ctx := ⟨s.external, answers, [], none, Engine.cpuInfo P⟩)
    (body := Wait4.execute (Engine.syscallArguments call.entry.context)) (P := Calling child tid call.task)
    (Q := HandlerResult child) ?_ (execute child phase _)
    ⟨.of_machine mi old, call.selected, Option.get_mem call.present⟩ took
  rintro k id addr n perm kind ⟨h, sel, row⟩
  refine ⟨h.grow .., ?_⟩
  unfold StackGrowth.grow
  split <;> exact ⟨sel, row⟩

end ProvableZdr.Gate.Proof.Procs.WaitCall
