import ProvableZdr.Gate.Proof.ReadOutcome
import ProvableZdr.Gate.Contracts.Coverage.MachineFields

namespace ProvableZdr.Gate.Proof.ReadParts
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Contracts.Wire

/-- A blocked PID 1 is not the current task (`KernelData.tasksValid`). -/
theorem read_blocked_not_current {s : KernelState} (mi : MachineInv s) {task : Task} {entry wait}
    (found : s.external.task? pid1 = some task) (phase : task.phase = .blocked entry wait) :
    s.external.current ≠ some pid1 := by
  intro current
  obtain ⟨_, procs⟩ := mi.procs
  have valid := procs.tasks
  simp [KernelData.tasksValid, KernelData.currentTask?, current, found, phase] at valid

/-- A measured `read` entry returns to the read wrapper's `ret` at `0x4000d0`: the only
number-0 syscall row is `0x4000ce`. -/
theorem read_return_pc {entry : SyscallEntry} (measured : Coverage.MeasuredEntry entry)
    (zero : (Engine.syscallNumber entry.context).toNat = 0) :
    entry.returnPoint.rip = 0x4000d0 := by
  obtain ⟨pc, rip, regs, _⟩ := measured
  have row := regs.row
  rw [zero] at row
  have pcNat : pc.toNat = 0x4000ce := by
    simp only [Coverage.syscallRows, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at row
    omega
  have pcEq : pc = 0x4000ce := BitVec.eq_of_toNat_eq pcNat
  subst pcEq
  rw [rip]
  rfl

/-- Every accepted frame length is at most a weights chunk plus its tag, `0x100010`. -/
theorem accepted_length_le {p : Phase} {t : UInt8} {n : Nat} (ok : lengthOk p t n = true) :
    n ≤ 0x100010 := by
  have frame : frameSize = 13857 := by decide
  unfold lengthOk at ok
  split at ok <;> (try split at ok) <;>
    simp only [beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq, Bool.false_eq_true] at ok
  all_goals first
    | omega
    | (rw [frame] at ok; omega)
    | (subst ok; unfold chunkSize; split <;> decide)
    | (rcases ok with ok | ok <;> (subst ok; unfold chunkSize; split <;> decide))

end ProvableZdr.Gate.Proof.ReadParts
