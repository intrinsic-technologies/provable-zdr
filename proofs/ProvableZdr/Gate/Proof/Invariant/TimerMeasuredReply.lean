import ProvableZdr.Gate.Proof.Invariant.TimerAllocReply
import ProvableZdr.Gate.Proof.Invariant.TimerFork
import ProvableZdr.Gate.Proof.Invariant.TimerReplyHandlers

namespace ProvableZdr.Gate.Proof.Timerfd
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls

/-- For a saved pending syscall the measured parent and child lists leave just
open, fork, execve and exit_group outside these handler frames. -/
theorem pending_except_lifetime {s u : KernelState} {tid es r answers}
    (mi : MachineInv s) (call : KernelData.PendingSyscall s.external tid)
    (other : (Engine.syscallNumber call.entry.context).toNat ∉ openReplyNumbers)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) : NoTimerfd u.external := by
  have census : (Engine.syscallNumber call.entry.context).toNat ∈ childReplyNumbers := by
    by_cases parent : tid = pid1
    · subst tid
      obtain ⟨_, found, phase⟩ := pendingSyscall_lookup call
      obtain ⟨pc, member, registers⟩ := mi.pid1Ctx.pending found phase
      exact pid1_reply_census _ registers.1.allowed
    · exact child_reply_census _ (mi.childCalls.pending_number parent call)
  rcases child_reply_census_split _ census with closed | fields | rest
  · exact timers_reply_closed mi call closed ran done_
  · simp only [fieldReplyNumbers, List.mem_cons, List.not_mem_nil, or_false] at fields
    rcases fields with dup | socket | arch | pipe
    · rw [show Engine.syscallNumber call.entry.context = 33 from BitVec.eq_of_toNat_eq dup] at ran
      exact timers_reply_dup2 mi ran done_
    · rw [show Engine.syscallNumber call.entry.context = 41 from BitVec.eq_of_toNat_eq socket] at ran
      exact timers_reply_socket_create mi ran done_
    · exact timers_reply_arch mi call (BitVec.eq_of_toNat_eq arch) ran done_
    · rw [show Engine.syscallNumber call.entry.context = 293 from BitVec.eq_of_toNat_eq pipe] at ran
      exact timers_reply_pipe_create mi ran done_
  · exact (other rest).elim

theorem pending_except_exec_exit {s u : KernelState} {tid es r answers}
    (mi : MachineInv s) (call : KernelData.PendingSyscall s.external tid)
    (other : Engine.syscallNumber call.entry.context ≠ 59 ∧ Engine.syscallNumber call.entry.context ≠ 231)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) : NoTimerfd u.external := by
  by_cases lifetime : (Engine.syscallNumber call.entry.context).toNat ∈ openReplyNumbers
  · simp only [openReplyNumbers, List.mem_cons, List.not_mem_nil, or_false] at lifetime
    rcases lifetime with opened | fork | exec | exitGroup
    · rw [show Engine.syscallNumber call.entry.context = 2 from BitVec.eq_of_toNat_eq opened] at ran
      exact timers_reply_open_any mi ran done_
    · have nr : Engine.syscallNumber call.entry.context = 57 := BitVec.eq_of_toNat_eq fork
      have parent : tid = pid1 := by
        apply Classical.byContradiction
        intro child
        have allowed := mi.childCalls.pending_number child call
        rw [nr] at allowed
        exact absurd allowed (by decide)
      subst tid
      rw [nr] at ran
      exact timers_fork_result mi.pid1.pid1Process mi.pid1.pid1Quiet mi.pid1.noKvm mi.timers
        call.selected ran done_
    · exact (other.1 (BitVec.eq_of_toNat_eq exec)).elim
    · exact (other.2 (BitVec.eq_of_toNat_eq exitGroup)).elim
  · exact pending_except_lifetime mi call lifetime ran done_

end ProvableZdr.Gate.Proof.Timerfd
