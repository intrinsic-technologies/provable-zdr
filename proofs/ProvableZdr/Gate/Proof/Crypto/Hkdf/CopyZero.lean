import ProvableZdr.Gate.CryptoBridge.Walk.CopyRepeat
import ProvableZdr.Gate.Proof.Crypto.Hkdf.MemcpyPhases
import ProvableZdr.Gate.CryptoBridge.Walk.CopyRepeatStep

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows
open Prelude X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift CryptoBridge
open LinuxUser LinuxUserProofs LinuxUserProofs.Bridge Spec Spec.Gate
open CryptoBridge.P256Body (CopySite)
attribute [local instance] bodyBindings

export CopyRepeat (copyRepeatOp)

structure CopyRepeatRow {text} (table : BodyTable text) (site : CopySite) : Prop where
  row : ∃ row, table.lookup (copyPC site).toNat = some row ∧ row.bytes = (copyRepeatOp site).bytes ∧
    refusalFree row.bytes = true ∧
    row.effect = repMovsStepEffect (8*site.width) (copyPC site) site.length

theorem copyRepeatRow (site : CopySite) : CopyRepeatRow HkdfBody.table site := by
  cases site <;> exact ⟨_,rfl,rfl,rfl,rfl⟩

end ProvableZdr.Gate.Proof.Crypto.HkdfRows
