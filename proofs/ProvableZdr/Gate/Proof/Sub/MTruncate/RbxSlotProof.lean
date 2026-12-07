import ProvableZdr.Gate.Proof.Sub.MTruncate.RbxAtBack
import ProvableZdr.Gate.Proof.Sub.MTruncate.RbxStores
import ProvableZdr.Gate.Proof.Sub.MTruncate.ProtectedRbx
import ProvableZdr.Gate.Proof.Sub.MTruncate.RbxCryptoParts

namespace ProvableZdr.Gate.Proof.Sub.MTruncate
open Spec Spec.Gate LinuxUser Kept

/-- Stores through phase pointers, saved syscalls and crypto invocations all
preserve the word that gate_phase later pops into RBX. -/
theorem phaseRbxSlotPremises : RbxSlotPremises := by
  refine ⟨rbxStores_of_table, fun p mem => ?_⟩
  exact {
    pending := fun _ parts _ => (rbxSlot_kernel_of_parts parts mem).1
    blocked := fun _ parts _ => (rbxSlot_kernel_of_parts parts mem).2
    crypto := fun inv parts past call _ => rbxCrypto_of_parts inv parts past call
  }

/-- The record-loop back edge keeps the RBX value established at the boot ingress. -/
theorem rbxAtBack_of_boot {Src : List Edge → KernelState → Prop}
    (parts : ∀ {h s}, Src h s → Parts h s)
    (boot : ∀ {h s w}, Invariant installed h s w → Src h s →
      (∀ {pre x tail}, h = pre ++ x :: tail → Src pre x.before) → Control.selected s →
      s.RIP.toNat = 0x400b56 → (s.regValue .rbx).toNat = 0x44bfa8) :
    ∀ {h s w}, Invariant installed h s w → Src h s →
      (∀ {pre x tail}, h = pre ++ x :: tail → Src pre x.before) → Control.selected s →
      s.RIP.toNat = 0x401146 → (s.regValue .rbx).toNat = 0x44bfa8 :=
  rbxAtBack_of parts boot phaseRbxSlotPremises

end ProvableZdr.Gate.Proof.Sub.MTruncate
