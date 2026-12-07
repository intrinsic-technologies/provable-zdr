import ProvableZdr.Gate.Contracts.Wire.ReadCallClassification
import ProvableZdr.Gate.Contracts.Coverage.KernelFrame
import LinuxUserProofs.VM.Decisions

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser LinuxUserProofs

/-- A read entry found blocked after a kernel frame was held by the
parent beforehand, with its original registers. -/
theorem carried_before_block {s u : KernelState} {task entry wait}
    (frame : Coverage.CtxFrame s u) (found : u.external.task? pid1 = some task)
    (blocked : task.phase = .blocked entry wait) :
    ∃ old, s.external.task? pid1 = some old ∧ Coverage.Carries old.phase entry := by
  obtain ⟨old,lookup,kept | ⟨_,parked⟩⟩ := frame.task task found
  · exact ⟨old,lookup,Coverage.Carries.of_kept kept (.inr (.inl ⟨wait,blocked⟩))⟩
  · rw [blocked] at parked
    contradiction

/-- At a reply while PID 1 is current, a surviving blocked read identifies
the actual observed call. An incoming blocked phase would violate the
machine's current-task invariant. -/
theorem blocked_read_parent_reply {s u : KernelState} {answers es task entry wait}
    (mi : MachineInv s) (current : s.external.current = some pid1)
    (frame : Coverage.CtxFrame s u) (found : u.external.task? pid1 = some task)
    (blocked : task.phase = .blocked entry wait) (zero : Engine.syscallNumber entry.context = 0) :
    ∃ c, (Edge.mk s (.reply answers) u es).call = some c ∧ c.tid = pid1 ∧ c.nr = 0 := by
  obtain ⟨old,lookup,pending | ⟨prior,earlier⟩ | ⟨code,interrupted⟩⟩ := carried_before_block frame found blocked
  · obtain ⟨ref,atCall,_sameTask,same⟩ := pendingSyscall?_of current lookup pending
    simp [Edge.call,current,atCall,same,zero]
  · obtain ⟨_,procs⟩ := mi.procs
    have valid := procs.tasks
    simp [KernelData.tasksValid,KernelData.currentTask?,current,lookup,earlier] at valid
  · exact (mi.pid1Ctx.not_interrupted lookup interrupted).elim

/-- When PID 1 itself resumes and stays blocked on a read, both ends
carry the same entry. The resume decision therefore observes syscall zero. -/
theorem blocked_read_parent_resume {s u : KernelState} {answers es task entry wait}
    (frame : Coverage.CtxFrame s u) (step : Engine.step P s (.resume pid1 answers) = .next u es)
    (found : u.external.task? pid1 = some task) (blocked : task.phase = .blocked entry wait)
    (zero : Engine.syscallNumber entry.context = 0) :
    ∃ c, (Edge.mk s (.resume pid1 answers) u es).call = some c ∧ c.tid = pid1 ∧ c.nr = 0 := by
  obtain ⟨old,lookup,held⟩ := carried_before_block frame found blocked
  have suspended : ∃ saved reason, old.phase = .blocked saved reason := by
    apply Classical.byContradiction
    intro absent
    rw [VM.engine_resume_notBlocked pid1 answers (fun t seen en why phase => by
      cases Option.some.inj (seen.symm.trans lookup)
      exact absent ⟨en,why,phase⟩)] at step
    contradiction
  obtain ⟨saved,reason,phase⟩ := suspended
  rcases held with pending | ⟨prior,same⟩ | ⟨code,interrupted⟩
  · rw [phase] at pending
    contradiction
  · cases (Task.Phase.blocked.inj (phase.symm.trans same)).1
    simp [Edge.call,lookup,phase,zero]
  · rw [phase] at interrupted
    contradiction

end ProvableZdr.Gate.Contracts.Wire
