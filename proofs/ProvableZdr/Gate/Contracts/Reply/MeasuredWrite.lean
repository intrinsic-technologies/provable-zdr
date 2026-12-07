import ProvableZdr.Gate.Contracts.Reply.PacketEntry
import ProvableZdr.Gate.Contracts.CallSetup.WrapperRows
import ProvableZdr.Gate.Contracts.Coverage.MachineFields

namespace ProvableZdr.Gate.Contracts.Reply
open Spec Spec.Gate Proof LinuxUser CallSetup

/-- Both a pending syscall and a reblocked write expose their original
architectural return PC through the reached PID-1 context. -/
theorem measured_write_return {s entry} (context : Coverage.Pid1Ctx s)
    (saved : SavedEntry s entry) (number : (Engine.syscallNumber entry.context).toNat = 1) :
    entry.returnPoint.rip = 0x400170 := by
  obtain ⟨task,lookup,pending⟩ := saved
  have measured : Coverage.MeasuredEntry entry := by
    rcases pending with pending | ⟨reason,blocked⟩
    · first
        | exact context.pending lookup pending
        | (have atTask := context task lookup; simpa only [pending] using atTask)
    · first
        | exact context.blocked lookup blocked
        | (have atTask := context task lookup; simpa only [blocked] using atTask)
  obtain ⟨pc,ret,registers,_⟩ := measured
  have unique : ∀ row ∈ Coverage.syscallRows, row.2 = 1 → row.1 = 0x40016e := by decide +kernel
  have site : pc = (0x40016e : BitVec 64) := BitVec.eq_of_toNat_eq (unique _ registers.row number)
  rw [ret,site]
  rfl

/-- A blocked PID-1 write is off CPU and its saved return resumes at the
measured wrapper RET. Both facts are available at any retry. -/
theorem blocked_write_position {s : KernelState} {task entry wait}
    (context : Coverage.Pid1Ctx s) (valid : s.external.tasksValid = true)
    (found : s.external.task? pid1 = some task) (blocked : task.phase = .blocked entry wait)
    (number : (Engine.syscallNumber entry.context).toNat = 1) :
    s.external.current ≠ some pid1 ∧ entry.returnPoint.rip = 0x400170 := by
  refine ⟨?_,measured_write_return context ⟨task,found,.inr ⟨wait,blocked⟩⟩ number⟩
  intro selected
  simp [KernelData.tasksValid,KernelData.currentTask?,selected,found,blocked] at valid

end ProvableZdr.Gate.Contracts.Reply
