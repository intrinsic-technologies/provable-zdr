import ProvableZdr.Gate.Proof.ReplyResult
import LinuxUserProofs.Process.ScheduleFrame
import ProvableZdr.Gate.Contracts.Wire.Ordinary

namespace ProvableZdr.Gate.Proof
open LinuxUser LinuxUserProofs Spec Spec.Gate

/-- The return point belongs to the live processor after a reply and to
the parked PID 1 task after a successful resume. -/
inductive ReturningCut (s : KernelState) (pc value : BitVec 64) : Prop where
  | live (selected : gateUser s) (rip : s.RIP = pc) (rax : s.regValue .rax = value)
  | parked {task ctx} (away : s.external.current ≠ some pid1) (found : s.external.task? pid1 = some task)
      (phase : task.phase = .parked ctx) (rip : ctx.RIP = pc) (rax : ctx.get .rax = value)

/-- The handler supplies its result and its exact emitted events in each
case. On resume it identifies the completed context in the task record. -/
inductive ReturningHandler (s : KernelState) (pc value : BitVec 64) (events : List Event) :
    Decision → Prop where
  | reply {answers} {call : KernelData.PendingSyscall s.external pid1} {r : Syscalls.Result}
      (caller : s.external.pendingSyscall? pid1 = some call)
      (allow : Engine.seccompVerdict s.external call = .allow)
      (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
        (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
      (ret : r.outcome = .returns value)
      (quiet : ∀ t, r.kernel.task? pid1 = some t → t.signalPending = false ∧ t.rseqNotify = false)
      (saved : ∀ c : KernelData.PendingSyscall r.kernel pid1, c.entry.returnPoint.rip = pc)
      (emitted : r.events = events) : ReturningHandler s pc value events (.reply answers)
  | resume {answers} {r : Syscalls.Result} {task : Task} {entry : SyscallEntry}
      (ran : Syscalls.run s.external answers (Syscalls.resume pid1) (Engine.cpuInfo P) = .ok r)
      (away : r.kernel.current ≠ some pid1) (found : r.kernel.task? pid1 = some task) (phase : task.phase = .parked (entry.complete value))
      (saved : entry.returnPoint.rip = pc) (emitted : r.events = events) :
      ReturningHandler s pc value events (.resume pid1 answers)

theorem returning_handler_cut {s u : KernelState} {pc value events d observed}
    (handler : ReturningHandler s pc value events d)
    (step : Engine.step P s d = .next u observed) : ReturningCut u pc value ∧ observed = events := by
  cases handler with
  | reply caller allow ran ret quiet saved emitted =>
    obtain ⟨c,rfl,es⟩ := returning_reply_state caller allow ran ret quiet step
    have user : gateUser (Engine.resumeSyscall {s with external := _} c (Engine.returnFromSyscall c.entry value)) := by
      exact ⟨c.selected, by simp [Engine.resumeSyscall, task?_setTask, Task.Phase.isUser]⟩
    refine ⟨.live user (saved c) ?_, es.trans emitted⟩
    change (c.entry.complete value).get .rax = value
    simp [SyscallEntry.complete, Machine.ThreadContext.get, Machine.ThreadContext.set]
  | resume ran away found phase saved emitted =>
    obtain ⟨rfl,es⟩ := accepted_resume_state ran step
    refine ⟨.parked away found phase saved ?_, es.trans emitted⟩
    simp [SyscallEntry.complete, Machine.ThreadContext.get, Machine.ThreadContext.set]

/-- Live and parked returns outside the memory cuts satisfy MachineCuts.
The parked phase also excludes a pending pause syscall. -/
theorem returning_machine_cuts {s : KernelState} {pc value h w}
    (cut : ReturningCut s pc value) (off : Contracts.Wire.OutsideCuts pc.toNat)
    (pendingBound : SendPendingCut installed h)
    (low : ∀ a, 0x1000 ≤ a → a < 0x3000 → Control.gateByte s a = none) :
    MachineCuts installed h s w := by
  cases cut with
  | live user rip rax =>
    rw [← rip] at off
    refine ⟨?_, fun _ hit => (off.2.1 hit).elim, fun _ hit => (off.2.2.1 hit).elim,
      fun _ hit => (off.2.2.2.1 hit).elim,
      fun ctx => (Contracts.Wire.user_away_pause user off.2.2.2.2.1 ctx).elim,
      CreateOpenCut.away (fun pc => off.2.2.2.2.2.2 (congrArg BitVec.toNat pc)),pendingBound,low⟩
    intro record
    exact (off.1 (congrArg BitVec.toNat record.2.2)).elim
  | parked away found phase rip rax =>
    refine ⟨fun record => (away record.1).elim, fun cur => (away cur).elim,
      fun cur => (away cur).elim, fun cur => (away cur).elim, ?_,fun selected => (away selected.1).elim,pendingBound,low⟩
    rintro (⟨c,context,hit⟩ | ⟨t,entry,other,pending,_⟩)
    · simp [Control.scrubContext, found, phase] at context
      subst c
      exact (off.2.2.2.2.1 (rip ▸ hit)).elim
    · obtain rfl := Option.some.inj (found.symm.trans other)
      simp [phase, Task.Phase.syscallEntry?] at pending

theorem wrapper_return_machine_cuts {s : KernelState} {pc value h w}
    (cut : ReturningCut s pc value) (wrapper : pc = 0x4000f8 ∨ pc = 0x400170)
    (pendingBound : SendPendingCut installed h)
    (low : ∀ a, 0x1000 ≤ a → a < 0x3000 → Control.gateByte s a = none) :
    MachineCuts installed h s w :=
  returning_machine_cuts cut (by rcases wrapper with rfl | rfl <;> decide +kernel) pendingBound low

end ProvableZdr.Gate.Proof
