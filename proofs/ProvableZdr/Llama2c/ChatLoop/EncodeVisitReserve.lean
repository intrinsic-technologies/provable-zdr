import ProvableZdr.Llama2c.ChatLoop.Slot
import ProvableZdr.Mallocng.Budget.History

namespace ProvableZdr.Llama2c.ChatLoop
open X86Proofs LinuxUser LinuxUserProofs Composition Composition.Concrete Mallocng

/-- Reserve at the address of the tokenizer's sorted vocabulary pointer. -/
def encodeReserveAt (slot : BitVec 64) (pos : Nat) (m : KernelData) (H : HeapState) : Prop :=
  DataRoom m H ((if memLoad m slot 64 = 0 then Budget.need 512000 else 0) +
    (512 - pos) * Budget.need 57)

/-- Remaining pages for the tokenizer in main's frame at chat entry. -/
abbrev encodeReserve (entry : KernelState) (pos : Nat) (m : KernelData) (H : HeapState) : Prop :=
  encodeReserveAt (mainBase entry + 384) pos m H

theorem encodeReserveAt.later {slot pos next m H} (room : encodeReserveAt slot pos m H)
    (advanced : pos ≤ next) : encodeReserveAt slot next m H := by
  intro proc lim current found
  have cap := room proc lim current found
  have le : 512 - next ≤ 512 - pos := by omega
  have mul := Nat.mul_le_mul_right (Budget.need 57) le
  exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left mul _) _) cap

/-- Split off this encode's costs while retaining the reserve for its successor. -/
theorem encodeReserve.atCall {entry pos m H} (reserve : encodeReserve entry pos m H)
    (more : pos < 512) :
    DataRoom m H (((if memLoad m (mainBase entry + 384) 64 = 0 then Budget.need 512000 else 0) +
      Budget.need 57) + (512 - (pos + 1)) * Budget.need 57) := by
  have count : 512 - pos = (512 - (pos + 1)) + 1 := by omega
  simpa only [encodeReserve, encodeReserveAt, count, Nat.add_mul, Nat.one_mul, Nat.add_assoc,
    Nat.add_comm, Nat.add_left_comm] using reserve

/-- Preserve the selected heap across a prompt frame or pipe operation that
    preserves both the current process and the tokenizer's sorted pointer. -/
theorem encodeReserve.transport {entry pos m H} (reserve : encodeReserve entry pos m H)
    {m' : KernelData} (process : m'.currentProcess? = m.currentProcess?)
    (sorted : memLoad m' (mainBase entry + 384) 64 = memLoad m (mainBase entry + 384) 64) :
    encodeReserve entry pos m' H := by
  unfold encodeReserve encodeReserveAt at *
  rw [sorted]
  exact fun proc lim selected found => reserve proc lim (process.symm.trans selected) found

/-- Once encode installed the sorted table, its remaining scratch reserve
    suffices at every subsequent position up to the next prompt. -/
theorem encodeReserve.ofRemainder {entry : KernelState} {pos next : Nat} {m : KernelData} {H}
    (room : DataRoom m H ((512 - (pos + 1)) * Budget.need 57))
    (advanced : pos < next) (sorted : memLoad m (mainBase entry + 384) 64 ≠ 0) :
    encodeReserve entry next m H := by
  unfold encodeReserve encodeReserveAt
  rw [if_neg sorted, Nat.zero_add]
  intro proc lim selected found
  have cap := room proc lim selected found
  have le : 512 - next ≤ 512 - (pos + 1) := by omega
  exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _) cap

end ProvableZdr.Llama2c.ChatLoop
