import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.ZeroCall
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.FieldEquality
import P256.Proofs.Generate.Zero.Correct

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.Program
attribute [local instance] bodyBindings

/-- Compare the accepted scalar against four zero limbs and preserve the wrapper frame. -/
theorem ecdhScalarZeroRows : EcdhScalarZeroRows := by
  intro x w image args h e ret state initial f g n m tick s v key tbl inside b row
  intro rc ep call machine valid fp src entered base start reads contained
  obtain ⟨pre,left,right⟩ := start
  have stack := fun a hit => contained a (.inr hit)
  have afterCall := Sec1.comparisonPrefix .scalar image v rc ep call machine valid fp src entered base pre left right
    (reads _ (by simp)) (reads _ (by simp)) stack
  obtain ⟨t,saved,jumped,run,post,value,frame,_⟩ := P256.Proofs.Generate.Zero.zero_correct_exact pre left right
  have finish := Sec1.comparisonTail .scalar image v rc ep call machine valid fp src entered pre stack saved jumped afterCall
  exact ⟨60,t,run,post,⟨value,frame⟩,finish⟩

end ProvableZdr.Gate.CryptoBridge.P256Body
