import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Kill.SleepReturn
import ProvableZdr.Gate.Proof.Machine.Extra.Wait4NativeHandlers
import ProvableZdr.Gate.Proof.Sub.MTruncate.Routed
import ProvableZdr.Gate.Contracts.CallSetup.PendingFrame

/-! # `Pid1SleepKept`: an edge that reports no PID-1 call keeps the entry PID 1 holds

The statement holds for any entry PID 1 carries, whatever its number:

* an interrupted entry does not occur (`MachineInv.pid1Ctx`);
* a pending entry holds the CPU (`MTruncate.pendingCurrent`). A reply then reports PID 1's call,
  and every other accepted decision keeps PID 1's task (`CallSetup.pending_nonreply_frame`);
* a blocked entry: PID 1's own resume reports its call, and every other accepted decision keeps
  the blocked phase, a child's reply included (`Extra.KernelStop.wait4_blocked_kept_of_handlers`
  with the native handler frame `Wait4Handler.native_handlers`). -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Kill
open Spec Spec.Gate LinuxUser LinuxUserProofs CallSetup NoChild

/-- Copy of the reply case of `MTruncate`'s private `pending_record`: a reply to a pending PID-1
call on the CPU reports it. -/
theorem pending_reply_call {s u : KernelState} {a es task entry}
    (cur : s.external.current = some pid1) (found : s.external.task? pid1 = some task)
    (phase : task.phase = .syscall entry) :
    ∃ c, (Edge.mk s (.reply a) u es).call = some c ∧ c.tid = pid1 := by
  obtain ⟨ref, at_, eq⟩ := LinuxUserProofs.taskAt?_of_task? found
  have pend : ref.task.phase.syscallEntry?.isSome = true := by
    simp [eq, phase, Task.Phase.syscallEntry?]
  have p : s.external.pendingSyscall? pid1 = some ⟨ref, cur, pend⟩ := by
    simp [KernelData.pendingSyscall?, at_, cur, pend]
  unfold Edge.call
  simp [cur, p]

/-- A resume of PID 1's blocked call reports it. -/
theorem blocked_resume_call {s u : KernelState} {a es task entry wait}
    (found : s.external.task? pid1 = some task) (phase : task.phase = .blocked entry wait) :
    ∃ c, (Edge.mk s (.resume pid1 a) u es).call = some c ∧ c.tid = pid1 := by
  unfold Edge.call
  simp [found, phase]

/-- `Pid1SleepKept` at a state with source facts. -/
theorem pid1SleepKept_at : Launch.Pid1SleepKeptAt := by
  intro h s w d u es task entry inv src mi step found carry _ quiet
  rcases carry with phase | ⟨wait, phase⟩ | ⟨code, phase⟩
  · have cur := MTruncate.pendingCurrent inv src.prefixMachine found phase
    by_cases rep : ∃ a, d = .reply a
    · obtain ⟨a, rfl⟩ := rep
      obtain ⟨c, call, who⟩ := pending_reply_call (u := u) (es := es) (a := a) cur found phase
      exact (quiet c call who).elim
    · obtain ⟨_, kept, _⟩ := pending_nonreply_frame cur found phase (fun a eq => rep ⟨a, eq⟩) step
      exact ⟨task, kept, .inl phase⟩
  · by_cases res : ∃ a, d = .resume pid1 a
    · obtain ⟨a, rfl⟩ := res
      obtain ⟨c, call, who⟩ := blocked_resume_call (u := u) (es := es) (a := a) found phase
      exact (quiet c call who).elim
    · exact Extra.KernelStop.wait4_blocked_kept_of_handlers
        Extra.KernelStop.Wait4Handler.native_handlers inv src step found phase
        (fun a eq => res ⟨a, eq⟩)
  · have saved := mi.pid1Ctx.2 task found
    rw [phase] at saved
    exact saved.elim

/-- `Pid1SleepKept` from source facts at every reachable state. -/
theorem pid1SleepKept_of (facts : Facts) : Launch.Pid1SleepKept := fun inv =>
  pid1SleepKept_at inv (facts inv)

end ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Kill
