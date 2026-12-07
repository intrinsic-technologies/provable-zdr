import ProvableZdr.Gate.Proof.Files.WeightsBuffer
import ProvableZdr.Gate.Proof.Files.WriteBufferChecks

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Files

/-- The write buffer at the release loop's advanced pointer lies in the RW
BSS for the ordinary chunks and the shorter final chunk. -/
theorem weights_writer_buffer_bounds {j : Nat} {raw : RawArguments}
    (remaining : raw.arg3.toNat ≤ chunkSize j)
    (pointer : raw.arg2 = 0x4510c0 + BitVec.ofNat 64 (chunkSize j - raw.arg3.toNat)) :
    0x408000 ≤ raw.arg2.toNat ∧ raw.arg2.toNat + raw.arg3.toNat ≤ 0x554728 := by
  have limit : chunkSize j ≤ 1048576 := by unfold chunkSize; split <;> decide
  have advanced : raw.arg2.toNat = 0x4510c0 + (chunkSize j - raw.arg3.toNat) := by
    rw [pointer]
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
    change (0x4510c0 + (chunkSize j - raw.arg3.toNat) % 2^64) % 2^64 = _
    rw [Nat.mod_eq_of_lt (a := chunkSize j - raw.arg3.toNat) (by omega),Nat.mod_eq_of_lt (by omega)]
  constructor <;> omega

end ProvableZdr.Gate.Proof.Files
