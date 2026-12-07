import ProvableZdr.Gate.Contracts.Coverage.IoctlPhase
import ProvableZdr.Gate.Contracts.Coverage.KernelFrame
import ProvableZdr.Gate.Contracts.CallSetup.KernelReplyTargets
import ProvableZdr.Gate.Contracts.SyscallSites.Pending
import ProvableZdr.Gate.Contracts.Attempt.Wait
import ProvableZdr.Gate.Proof.Machine.Defs
import ProvableZdr.Gate.Proof.ProcFrames

namespace ProvableZdr.Gate.Proof.Coverage.IoctlPending
open Spec Spec.Gate LinuxUser LinuxUserProofs CallSetup

/-- The NSM handler returns a value and preserves PID 1's empty signal queue. Completion
therefore selects the caller in user mode on both error and successful ioctl returns. -/
theorem replySelected {h s w u es answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (p : KernelData.PendingSyscall s.external pid1) (pending : s.external.pendingSyscall? pid1 = some p)
    (number : Engine.syscallNumber p.entry.context = 16)
    (step : Engine.step P s (.reply answers) = .next u es) : Control.selected u := by
  have before : s.external.task? pid1 = some p.task := Option.get_mem p.present
  obtain ⟨r, ran, done_⟩ := Contracts.Attempt.reply_exec pending (mi.seccomp _ _ before) step
  obtain ⟨table, lookup, fd, named, target, _⟩ := mi.fds.nsmIoctl.1 p number rfl
  have site : NsmDescriptorAt (Engine.syscallArguments p.entry.context) s.external :=
    ⟨table, fd, 2, lookup, named.symm, target⟩
  obtain ⟨signals, value, returned⟩ := nsm_dispatch site (number ▸ ran)
  cases hit : r.kernel.pendingSyscall? pid1 with
  | none =>
    simp only [Engine.completeSyscall, returned, Rseq.guardTransition] at done_
    split at done_
    · split at done_
      · exact absurd done_ ProvableZdr.Gate.LinuxLemmas.gap_ite_ne_next
      · simp [hit] at done_
    · contradiction
  | some q =>
    have after : r.kernel.task? pid1 = some q.task := Option.get_mem q.present
    have same : taskSignalView q.task = taskSignalView p.task := by
      simpa [before, after] using signals.tasks pid1
    have equal := congrArg (fun row => row.2.2.2.1 ||
      !(row.2.2.1.filter fun info => !Signal.member row.2.2.2.2 info.number).isEmpty) same
    have quiet := (show q.task.signalPending = p.task.signalPending from equal).trans
      (inv.endpoint.pid1Quiet.not_pending before)
    exact (returning_syscall_pc hit returned quiet done_).1

/-- A framed decision can only retain a saved ioctl. A reply ends that interval, and any
accepted non-reply keeps the selected pending task exactly. -/
theorem of_frame {h s w u d es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (old : IoctlPending s) (frame : CtxFrame s u) (step : Engine.step P s d = .next u es) :
    IoctlPending u := by
  intro t entry row nr saved
  obtain ⟨prior, was, kept | ⟨_, parked⟩⟩ := frame.task t row
  · have previous : prior.phase = .syscall entry ∨ ∃ w, prior.phase = .blocked entry w := by
      rcases saved with pending | ⟨wait, blocked⟩
      · rw [pending] at kept
        exact kept
      · rw [blocked] at kept
        rcases kept with waiting | ⟨pending, _⟩
        · exact .inr waiting
        · exact .inl pending
    obtain ⟨current, pending⟩ := old was nr previous
    by_cases response : ∃ a, d = .reply a
    · obtain ⟨answers, rfl⟩ := response
      obtain ⟨ref, hit, _, eq⟩ := pendingSyscall?_of current was pending
      have user := (replySelected inv mi ref hit (eq ▸ nr) step).2
      rcases saved with calling | ⟨wait, blocked⟩ <;> simp_all [Task.Phase.isUser]
    · obtain ⟨active, same, _⟩ := pending_nonreply_frame current was pending
        (fun a eq => response ⟨a, eq⟩) step
      cases Option.some.inj (same.symm.trans row)
      exact ⟨active, pending⟩
  · rcases saved with calling | ⟨wait, blocked⟩ <;> simp_all

/-- A newly issued measured ioctl executes the NSM SYSCALL row with PID 1 still selected. -/
theorem issueCurrent {h s w u es i entry} (inv : Invariant installed h s w) (sel : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es)
    (ret : entry.returnPoint.rip = s.RIP + 2) (measured : MeasuredEntry entry)
    (nr : Engine.syscallNumber entry.context = 16) : u.external.current = some pid1 := by
  obtain ⟨pc, returnPC, regs, _⟩ := measured
  have row := regs.row
  rw [nr] at row
  have only : ∀ r ∈ syscallRows, r.2 = 16 → r.1 = 0x4000f6 := by decide
  have wherePC : pc = 0x4000f6 := BitVec.eq_of_toNat_eq (only _ row rfl)
  have ip : s.RIP = (0x4000f6 : BitVec 64) := by
    have eq := congrArg (fun p : BitVec 64 => p - 2) (ret.symm.trans returnPC)
    rw [wherePC] at eq
    simp only [BitVec.add_sub_cancel] at eq
    exact eq.trans (by rfl)
  obtain ⟨next, _, _, run, current, _⟩ :=
    SyscallSites.pending_entry .nsmIoctl inv.endpoint.refined.machine sel ip i
  cases (Step.Result.next.inj (run.symm.trans step)).1
  exact current

end ProvableZdr.Gate.Proof.Coverage.IoctlPending
