import ProvableZdr.Gate.Proof.Invariant.TimerChildFrames
import ProvableZdr.Gate.Proof.Invariant.TimerTable
import ProvableZdr.Gate.Contracts.Sink.Growth

namespace ProvableZdr.Gate.Proof.Timerfd
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls

/-- A returning handler may be retried after stack growth. The driver sweep
also preserves timer freedom after the final successful attempt. -/
theorem retry_return_no_timerfd {k : KernelData} {nr raw answers cpu r} {action : RawArguments → SysM (BitVec 64)}
    (which : catalog.lookup nr = some (Handler.returning fun raw => growingStacks (action raw)))
    (free : NoTimerfd k)
    (body : ∀ (ctx : Context) v last, NoTimerfd ctx.kernel →
      (action raw).run ctx = .ok (v,last) → NoTimerfd last.kernel)
    (ran : Syscalls.execute k nr raw answers cpu = .ok r) : NoTimerfd r.kernel := by
  obtain ⟨value, mid, space, last, rawRun, _, release, kernel⟩ := Files.dispatch_return which ran
  rw [kernel]
  apply release_no_timerfd _ release
  apply Contracts.Sink.growing_stacks_preserves _ NoTimerfd NoTimerfd body _ free rawRun
  intro k id start count permissions kind old
  unfold StackGrowth.grow
  split <;> exact old

theorem arch_dispatch_no_timerfd {k : KernelData} {raw answers cpu r} (free : NoTimerfd k)
    (ran : Syscalls.execute k 158 raw answers cpu = .ok r) : NoTimerfd r.kernel := by
  apply retry_return_no_timerfd (action := fun raw => ArchPrctl.execute (raw.arg1.setWidth 32) raw.arg2)
    rfl free _ ran
  intro ctx value last old run
  rcases Installs.arch_run _ _ run with handled | ⟨tid, t, entry, _, _, same⟩
  · exact old.of_kept_files handled.replied.files
  · rw [same]
    exact old

theorem timers_reply_arch {s u : KernelState} {answers t r es} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external t) (nr : Engine.syscallNumber call.entry.context = 158)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s t r = .next u es) : NoTimerfd u.external := by
  have fields := KernelFrame.childArchEffect mi call nr ran
  rw [nr] at ran
  exact (arch_dispatch_no_timerfd mi.timers ran).of_kept_files
    (ChildKept.complete fields.ready fields.kept done_).files

end ProvableZdr.Gate.Proof.Timerfd
