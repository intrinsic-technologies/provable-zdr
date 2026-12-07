import ProvableZdr.Gate.Proof.Machine.KernelFrame.ReplyHandlers
import ProvableZdr.Gate.Contracts.Attempt.Wait
import ProvableZdr.Gate.Proof.Files.Reply
import ProvableZdr.Gate.Proof.Invariant.NoArmedTimer

namespace ProvableZdr.Gate.Proof.Timerfd
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- A retained description can change a timer's payload only if the original
description was itself a timer. -/
theorem NoTimerfd.of_kept_files {k u : KernelData} (free : NoTimerfd k)
    (files : FilesKept k u) : NoTimerfd u := by
  intro id after state found timer
  have prior : ∃ before, k.openFiles.openFiles.get? id = some before ∧
      after.status = before.status ∧ TargetKept before.target after.target := by
    first | exact files.opened id after found | exact files id after found
  obtain ⟨before, old, _, target⟩ := prior
  rcases target with same | ⟨_, _, epoll, _⟩ | ⟨_, _, eventfd, _⟩ | ⟨_, prior, _, tag⟩
  · exact free id before state old (same.symm.trans timer)
  · rw [timer] at epoll; contradiction
  · rw [timer] at eventfd; contradiction
  · exact free id before prior old tag

/-- Apply the process handler census to the actual dispatch and its signal
completion. This covers calls from PID 1 and its child. -/
theorem timers_reply_closed {s u : KernelState} {answers tid r es}
    (mi : MachineInv s) (call : KernelData.PendingSyscall s.external tid)
    (closed : (Engine.syscallNumber call.entry.context).toNat ∈ closedReplyNumbers)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) : NoTimerfd u.external := by
  let ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  obtain ⟨handled, ordinary⟩ := Handlers.closed ready mi.sockets (KernelFrame.callerTargets mi call)
    (KernelFrame.ioctlSite mi call) closed ran
  have mid := mi.timers.of_kept_files handled.replied.files
  exact mid.of_kept_files (ChildKept.complete (handled.ready ready) (by first | exact ordinary.1 | exact ordinary) done_).files

/-- Writing a starting child's TID, installing its user context and delivering
its first signals all keep the description table timer-free. -/
theorem timers_start {s u : KernelState} {answers t address r es} {ctx : Machine.ThreadContext}
    (mi : MachineInv s)
    (ran : Syscalls.run s.external answers (Syscalls.Clone.start address) (Engine.cpuInfo P) = .ok r)
    (start : Engine.deliverSignals P {ctx.installUser s with
      external := r.kernel.modifyTask t fun t => {t with phase := .user}} t r.events = .next u es) :
    NoTimerfd u.external := by
  obtain ⟨rows, live⟩ := (Walk.run_action (Walk.cloneStart address) ran).started t
  have ready := live (Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions)
  have free := mi.timers.of_kept_files rows.files
  exact free.of_kept_files (ChildKept.default_delivery (s := {ctx.installUser s with external := _})
    ready start).files

end ProvableZdr.Gate.Proof.Timerfd
