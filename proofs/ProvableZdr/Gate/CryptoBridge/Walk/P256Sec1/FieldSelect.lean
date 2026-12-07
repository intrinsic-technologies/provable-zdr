import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.AffineField
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.FieldSelectSetup
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.FieldSelectCall
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.FieldSelectFinish
import P256.Proofs.Field.Preserve

namespace ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.Program
attribute [local instance] bodyBindings

/-- The paired execution at 0x114380 returns the Montgomery value selected by CL. -/
theorem fieldSelectRows : FieldSelectRows := by
  intro take x y w image args h e ret state initial f g n m tick s v key body inside b atRow
  intro rc ep call machine valid fp src entered base start reads contained
  obtain ⟨pre,choice,left,right⟩ := start
  have stack : ∀ a, (Stack.region s 128).Contains a → p256Owned w e a :=
    fun a hit => contained a (.inr hit)
  obtain ⟨t,fifteen,st,atCall⟩ := fieldSelectSetup image v rc ep call machine valid fp src entered pre choice
    (reads _ (by simp)) stack base
  obtain ⟨count,u,ran,returned,atCopy⟩ := fieldSelectCall image v rc ep call machine valid fp src entered pre
    (reads _ (by simp)) stack fifteen st atCall
  obtain ⟨z,total,result,bytes,atReturn⟩ := fieldSelectFinish image v rc ep call machine valid fp src entered pre stack
    (fun a hit => contained a (.inl hit)) ran returned atCopy
  refine ⟨count+12,z,total,result,?_,atReturn⟩
  cases take
  · exact left.of_bytes_eq bytes
  · exact right.of_bytes_eq bytes

end ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
