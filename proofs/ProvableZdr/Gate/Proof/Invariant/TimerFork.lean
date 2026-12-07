import ProvableZdr.Gate.Proof.Invariant.NoArmedTimer
import ProvableZdr.Gate.Proof.Machine.ForkRows
import ProvableZdr.Gate.Contracts.Sink.ReplyCompletion

namespace ProvableZdr.Gate.Proof.Timerfd
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls

theorem timers_fork_result {s u : KernelState} {answers es raw r}
    (init : Pid1ProcessFacts s.external) (quiet : Cleanup.Pid1SignalsQuiet s.external)
    (clean : VM.NoKvm s.external) (free : NoTimerfd s.external) (selected : s.external.current = some pid1)
    (dispatch : Syscalls.execute s.external 57 raw answers (Engine.cpuInfo P) = .ok r)
    (completed : Engine.completeSyscall P s pid1 r = .next u es) : NoTimerfd u.external := by
  have which : catalog.lookup 57 = some (Handler.returning fun _ => Fork.execute) := rfl
  obtain ⟨v, last, _, _, raw, _, _, _⟩ := Files.dispatch_return which dispatch
  have frame := ForkRows.raw selected raw
  obtain ⟨cur, _, files, kvm⟩ := frame.tables
  have vm := Contracts.Attempt.noKvm_of_tables clean files kvm
  have present : last.kernel.currentTask?.isSome = true := by
    obtain ⟨t, found, _⟩ := init.task
    obtain ⟨t', hit, _⟩ := frame.pid1_to found
    simp [KernelData.currentTask?, cur, selected, hit]
  obtain ⟨out, kernel⟩ := fork_dispatch_kernel raw vm.allKvmReferenced present dispatch
  have calm {t : Task} (found : r.kernel.task? pid1 = some t) : t.signalPending = false := by
    rw [kernel] at found
    -- The fork settles PID 1's flag only; its signal fields are kept.
    obtain ⟨t0, was, same⟩ := frame.pid1_of found
    have q := quiet.not_pending was
    exact (congrArg Task.signalPending same).trans q
  apply free.of_files
  exact (congrArg Prod.snd (Contracts.Sink.reply_completion_tables (.inl ⟨v, out⟩)
    (fun _ h => calm h) completed)).trans ((congrArg KernelData.openFiles kernel).trans files)

end ProvableZdr.Gate.Proof.Timerfd
