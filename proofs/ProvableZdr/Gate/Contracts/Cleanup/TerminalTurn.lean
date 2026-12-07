import ProvableZdr.Gate.Contracts.Cleanup.PauseGuard
import ProvableZdr.Gate.Contracts.Cleanup.PauseInstructions
import ProvableZdr.Gate.Contracts.Cleanup.ScrubEffect
import LinuxUserProofs.VM.Decisions

namespace ProvableZdr.Gate.Proof.Cleanup
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls

/-- A scheduling decision cannot wake PID 1 from pause. This uses the reached
init process's empty group-exit state, even when another task is current. -/
theorem pid1_pause_reject_schedule {s : KernelState} {t : Task} {entry : SyscallEntry}
    (parent : Pid1ProcessFacts s.external) (found : s.external.task? pid1 = some t)
    (blocked : t.phase = .blocked entry .pause) : Engine.step P s (.schedule pid1) = .reject := by
  obtain ⟨root,lookup,group,_,_⟩ := parent.task
  cases Option.some.inj (lookup.symm.trans found)
  obtain ⟨proc,seen,live,_,_⟩ := parent.group
  obtain ⟨ref,atRef,task⟩ := LinuxUserProofs.taskAt?_of_task? found
  change (if (s.external.current.isNone && s.external.notifyingChild.isSome) = true then
    Step.Result.reject else Engine.schedule P s pid1) = .reject
  have body : Engine.schedule P s pid1 = .reject := by
    by_cases sel : s.external.current = some pid1 <;>
      simp [Engine.schedule,atRef,task,blocked,sel,group,seen,live,Id.run] <;> rfl
  rw [body,ite_self]

/-- Decision classes covered by the final REP, the pause instructions, and the pending or blocked pause. -/
inductive TerminalTurn (s : KernelState) : Decision → Prop
  | scrub (i : StepInputs) (active : Control.selected s) (pc : s.RIP = 0x4000a7) : TerminalTurn s (.run i)
  | number (i : StepInputs) (active : Control.selected s) (pc : s.RIP = 0x4000a9) : TerminalTurn s (.run i)
  | enter (i : StepInputs) (active : Control.selected s) (pc : s.RIP = 0x4000ae)
      (rax : s.regValue .rax = 34) : TerminalTurn s (.run i)
  | reply (answers : List Answer) (c : KernelData.PendingSyscall s.external pid1)
      (pending : s.external.pendingSyscall? pid1 = some c) (nr : Engine.syscallNumber c.entry.context = 34) :
      TerminalTurn s (.reply answers)
  | schedule (t : Task) (entry : SyscallEntry) (found : s.external.task? pid1 = some t)
      (blocked : t.phase = .blocked entry .pause) : TerminalTurn s (.schedule pid1)
  | resume (answers : List Answer) (t : Task) (entry : SyscallEntry) (found : s.external.task? pid1 = some t)
      (blocked : t.phase = .blocked entry .pause) (off : s.external.current ≠ some pid1) : TerminalTurn s (.resume pid1 answers)

/-- Discharges the release postcondition for all packets at these cuts. Accepted turns
preserve the cursor and planned frames and emit no events or NSM requests. -/
theorem terminal_turn {h s w d} (inv : Invariant installed h s w) (site : siteAt h s = .cleanup)
    (cut : TerminalTurn s d) : Engine.step P s d = .reject ∨
    ∃ u, Engine.step P s d = .next u [] ∧
      let e := Edge.mk s d u []
      Effect installed h w e w ∧ planned installed (h ++ [e]) w = planned installed h w ∧
        (installed.nsm.observe e).1 = [] := by
  cases cut with
  | scrub i active pc => exact Or.inr (terminal_scrub_run_effect inv active pc site i)
  | number i active pc =>
    obtain ⟨u,step,_,_,result⟩ := pause_number_effect inv active pc i
    exact Or.inr ⟨u,step,result⟩
  | enter i active pc nr => exact Or.inr (pause_syscall_effect inv active pc nr i)
  | reply answers c pending nr =>
    cases answers with
    | cons a tail =>
      exact Or.inl (pid1_pause_reply inv.endpoint.pid1Quiet pending nr (inv.endpoint.pid1Process.seccomp c) (a :: tail))
    | nil =>
      obtain ⟨u,run,_,trace,_⟩ := pid1_pause_trace inv pending nr
      exact Or.inr ⟨u,run,pid1_pause_effect inv site pending nr run,trace.plan,trace.requests⟩
  | schedule t entry found blocked => exact Or.inl (pid1_pause_reject_schedule inv.endpoint.pid1Process found blocked)
  | resume answers t entry found blocked off =>
    exact Or.inl (pid1_pause_reject_resume answers found blocked off (inv.endpoint.pid1Quiet.not_pending found))

end ProvableZdr.Gate.Proof.Cleanup
