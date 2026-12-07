import ProvableZdr.Gate.Contracts.CallSetup.LiveFrames
import ProvableZdr.Gate.Contracts.CallSetup.ReturnSlots

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof Proof.CallSetup LinuxUser LinuxUserProofs LinuxUserProofs.Bridge X86 X86Proofs X86.UserProcess X86Proofs.VM

/-- The words popped at the two return sites shared by public sends. -/
def PublicReturnFrames : Prop :=
  ∀ {h s w}, Invariant installed h s w → Control.selected s →
    (s.RIP = 0x400170 ∨ s.RIP = 0x4009b4) →
    ∃ f tail, callStack h = f :: tail ∧ stackTop s = f.continuation ∧
      (s.RIP = 0x4009b4 → f.continuation = 0x40000f)

/-- Read the eight saved bytes of the actual top frame at the write wrapper
or gate_main RET. At the latter the outer invocation returns to the cleanup jump. -/
theorem public_return_frames {h s} (live : LiveFrames h s) (active : Control.selected s)
    (atRet : s.RIP = 0x400170 ∨ s.RIP = 0x4009b4)
    (aligned : 0x400000 ≤ s.RIP.toNat → s.RIP.toNat < 0x407000 →
      Qemu.image.byte (0x23000 + (s.RIP.toNat - 0x400000)) = 0xc3 →
      ∃ f tail, callStack h = f :: tail ∧ stackPtr s = f.slot)
    (main : ∀ f tail, s.RIP = 0x4009b4 → callStack h = f :: tail → f.continuation = 0x40000f) :
    ∃ f tail, callStack h = f :: tail ∧ stackTop s = f.continuation ∧
      (s.RIP = 0x4009b4 → f.continuation = 0x40000f) := by
  have lo : 0x400000 ≤ s.RIP.toNat := by rcases atRet with p | p <;> rw [p] <;> decide
  have hi : s.RIP.toNat < 0x407000 := by rcases atRet with p | p <;> rw [p] <;> decide
  have opcode : Qemu.image.byte (0x23000 + (s.RIP.toNat - 0x400000)) = 0xc3 := by
    rcases atRet with p | p <;> rw [p] <;> decide +kernel
  obtain ⟨f,tail,head,slot⟩ := aligned lo hi opcode
  have saved := live f (by rw [head]; exact List.mem_cons_self)
  exact ⟨f,tail,head,saved.stackTop_eq active slot,fun pc => main f tail pc head⟩

end ProvableZdr.Gate.Contracts.Wire
