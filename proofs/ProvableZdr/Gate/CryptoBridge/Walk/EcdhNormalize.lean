import P256.Proofs.Ecdh.Normalize.Finish.Output.Blocks
import X86Proofs.Lift.Lockstep
import ProvableZdr.Gate.CryptoBridge.Walk.GuardedTrace

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open X86 X86.Machine X86.UserProcess X86Proofs
open P256.Proofs.Ecdh.Normalize.Finish.Output P256.Spec.Program P256.Spec.Program.Routines
attribute [local instance] bodyBindings

/-- Raw loads, register operations and cross-page stores in the normalization
block establish every measured row's guard when it is actually executed. -/
theorem normalize_checked : _root_.Crypto.BlockRow.Checked table.guardedRamWrites? outputRows := by
  intro row member
  simp only [outputRows, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    intro s ip ready pre
    apply BodyTable.checkRawRow _ rfl ?guard ?components ip ready pre
    case components => intro t; rfl
    case guard =>
      intro t pos raw
      first | exact pos | exact raw | exact ⟨pos, raw.read.low, raw.read.mem⟩
            | exact ⟨pos, raw.write.low, raw.write.mem, raw.write.tables⟩

end ProvableZdr.Gate.CryptoBridge.P256Body
