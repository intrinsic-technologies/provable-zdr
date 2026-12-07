import ProvableZdr.Gate.CryptoBridge.Walk.PublicPointCall
import ProvableZdr.Gate.CryptoBridge.Walk.PublicLoopSetup
import ProvableZdr.Gate.CryptoBridge.Walk.PublicPointInverse
import ProvableZdr.Gate.CryptoBridge.Walk.PublicInverseSelect
import ProvableZdr.Gate.CryptoBridge.Walk.PublicCoordinateSave
import ProvableZdr.Gate.CryptoBridge.Walk.PublicPointTail
import P256.Proofs.PublicPoint.Value

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Spec P256.Proofs.Program P256.Proofs.PublicPoint
attribute [local instance] bodyBindings

/-- The physical public-point routine at 0x10e6f0, paired instruction by
instruction from its entry to its RET. The basepoint table, its eight point
operations and the radix call are paired here. The projective loop, the field
inverse, field multiplication and field selection are the four named nested
providers. -/
theorem publicPointRowsOf (loopRows : ProjectiveLoopRows) (inverse : PublicInverseRows)
    (select : PublicSelectRows) (multiply : PublicMultiplyRows) : PublicPointRows := by
  intro d w image args h e ret state initial f g n m j s v
  intro _ _ _ _ _ rc ep call machine valid fp src outer atEntry entryPre reads insideH
  obtain ⟨pre, scalar⟩ := entryPre
  have stackIn : ∀ a, (Stack.region s 3352).Contains a → p256Owned w e a := fun a hit => insideH a (.inr hit)
  have both : ∀ a, (registerRegion s .rdi 65).Contains a ∨ (Stack.region s 3352).Contains a →
      p256Owned w e a := insideH
  have input : v.Covers (registerRegion s .rsi 32) := reads _ (List.mem_singleton.mpr rfl)
  have at0 : P256At image v j 0x10e6f0 (fun _ => False) := atEntry
  obtain ⟨f1,u1,run1,ready1,at1⟩ := publicLoopSetup image v rc ep call machine valid fp src outer at0 pre
    multiply scalar input stackIn
  have to1 := outer.trans run1
  obtain ⟨f2,u2,run2,mult,at2⟩ := publicPointLoopCall loopRows image v rc ep call machine valid fp src outer
    (by omega) to1 at1 pre ready1 stackIn
  have to2 := to1.trans run2
  obtain ⟨f3,u3,run3,inv,at3⟩ := publicPointInverse inverse image v rc ep call machine valid fp src outer
    (by omega) to2 at2 pre mult stackIn
  have to3 := to2.trans run3
  obtain ⟨f4,u4,run4,sel,at4⟩ := publicInverseSelect select image v rc ep call machine valid fp src outer
    (by omega) to3 at3 pre inv both
  have to4 := to3.trans run4
  obtain ⟨f5,u5,run5,xp,at5⟩ := publicXProduct multiply image v rc ep call machine valid fp src outer
    (by omega) to4 at4 pre sel both
  have to5 := to4.trans run5
  obtain ⟨f6,u6,run6,coords,at6⟩ := publicYProduct multiply image v rc ep call machine valid fp src outer
    (by omega) to5 at5 pre xp both
  have to6 := to5.trans run6
  obtain ⟨u7,run7,saved,at7⟩ := publicSaveCoordinates image v rc ep call machine valid fp src outer
    (by omega) to6 at6 pre coords stackIn
  have to7 := to6.trans run7
  obtain ⟨u8,run8,prepared,at8⟩ := publicPrepareCoordinates image v rc ep call machine valid fp src outer
    (by omega) to7 at7 pre saved stackIn
  have to8 := to7.trans run8
  obtain ⟨f9,u9,run9,chosen,at9⟩ := publicOutputSelect select image v rc ep call machine valid fp src outer
    (by omega) to8 at8 pre prepared both
  have to9 := to8.trans run9
  obtain ⟨u,run10,result,affine,final⟩ := publicPointTail image v rc ep call machine valid fp src outer
    (by omega) to9 at9 pre chosen both
  rw [model_toAffine d scalar.1] at affine
  refine ⟨f1+f2+f3+f4+f5+f6+22+14+f9+15,u,
    ((((((((run1.trans run2).trans run3).trans run4).trans run5).trans run6).trans run7).trans run8).trans run9).trans run10,
    result,affine,?_⟩
  have ticks : j+(f1+f2+f3+f4+f5+f6+22+14+f9+15) = j+f1+f2+f3+f4+f5+f6+22+14+f9+15 := by omega
  rw [ticks]
  exact final

end ProvableZdr.Gate.CryptoBridge.P256Body
