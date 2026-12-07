import ProvableZdr.Gate.Proof.Pid1Prov.ForkCaller
import ProvableZdr.Gate.Proof.Machine.ExtraDefs

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup Census.Prov

/-- Convert an eight-byte observation in PID 1's own mapping to the record's
byte predicate. The little-endian decoding conventions agree at every index. -/
theorem wordAt_taskBytes {s a v} (word : WordAt s a v) :
    Extra.taskBytes s pid1 a (Extra.leBytes 8 v) := by
  intro j small
  have hj : j < 8 := by simpa [Extra.leBytes] using small
  change Control.gateByte s (a+j) = some _
  rw [word.2.2 j hj]
  simp [Extra.leBytes, Nat.shiftRight_eq_div_pow, Nat.pow_mul]

/-- Once the fork CALL is identified as the live top frame, its saved bytes
give exactly the return-word component of ForkSetupAt. -/
theorem forkReturnBytes_of_slot {s f} (saved : SlotSaved s f)
    (top : s.regValue .rsp = f.slot) (ret : f.continuation = 0x4037aa)
    (bound : f.slot.toNat + 8 ≤ 2^64) :
    Extra.taskBytes s pid1 (s.regValue .rsp).toNat (Extra.leBytes 8 0x4037aa) := by
  rw [top]
  apply wordAt_taskBytes
  refine ⟨by decide, bound, fun j hj => ?_⟩
  have observed := saved j hj
  have address : (f.slot + BitVec.ofNat 64 j).toNat = f.slot.toNat + j := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show j < 2^64 by omega),
      Nat.mod_eq_of_lt (by omega)]
  simpa only [address, ret, show (0x4037aa : BitVec 64).toNat = (0x4037aa : Nat) from rfl] using observed

/-- At the fork issue the measured invocation supplies the session base and
the exact live return bytes, using only the source history and frame facts. -/
theorem forkBaseReturn_of_table {h s w} (inv : Invariant installed h s w) (past : PriorTransfers h)
    (machines : ∀ e ∈ h, MachineInv e.before) (frames : LiveFrames h s)
    (on : Control.selected s) (pc : s.RIP = 0x400214) :
    (s.regValue .rbx).toNat = 0x44e040 ∧
      Extra.taskBytes s pid1 (s.regValue .rsp).toNat (Extra.leBytes 8 0x4037aa) := by
  obtain ⟨base,f,member,slot,ret,bound⟩ := forkFrame_of_table inv past machines on pc
  exact ⟨base,forkReturnBytes_of_slot (frames f member) slot ret bound⟩

end ProvableZdr.Gate.Proof.Pid1Prov
