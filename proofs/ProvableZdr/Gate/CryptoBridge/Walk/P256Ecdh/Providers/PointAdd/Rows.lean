import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Providers.PointAdd
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Providers.PointAdd.Combinations
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Providers.PointAdd.Output
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Providers.PointAdd.Return

set_option autoImplicit false
namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Spec.Program P256.Proofs.Program P256.Proofs.Program.ScalarFrame P256.Proofs.Field
open P256.Proofs P256.Proofs.Projective.Add PointAdd
attribute [local instance] bodyBindings

/-- Projective addition at 0x1051f0 as nested rows: three products, fifteen cross-term calls,
sixteen combinations, nine output calls and the epilogue. Field multiplication is the only
callee still taken as a provider. -/
theorem ecdhPointAddRowsOf (multiply : Sec1.FieldMultiplyRows) : EcdhPointAddRows := by
  intro lhsPoint rhsPoint w image args h e ret state initial f g n m tick s v key table inside b atRow
  intro rc ep call machine valid fp src path start pre reads contained
  obtain ⟨cp,lhs,rhs⟩ := pre
  have leftRead : v.Covers (registerRegion s .rdi 96) := reads _ (by simp)
  have rightRead : v.Covers (registerRegion s .rsi 96) := reads _ (by simp)
  obtain ⟨n1,t1,run1,at1,f1,ip1,products⟩ := pointAddProducts image v rc ep call machine valid fp src path cp start
    contained leftRead rightRead lhs rhs multiply
  obtain ⟨n2,t2,run2,at2,f2,ip2,cross⟩ := pointAddCrossTerms image v rc ep call machine valid fp src path cp
    contained leftRead rightRead (Nat.le_add_right _ _) (path.trans run1) at1 f1 ip1 products multiply
  obtain ⟨n3,t3,run3,at3,f3,ip3,combinations⟩ := pointAddCombinations image v rc ep call machine valid fp src path cp
    contained leftRead rightRead (by omega) ((path.trans run1).trans run2) at2 f2 ip2 cross multiply
  obtain ⟨n4,t4,run4,at4,f4,ip4,value⟩ := pointAddOutput image v rc ep call machine valid fp src path cp
    contained leftRead rightRead (by omega) (((path.trans run1).trans run2).trans run3) at3 f3 ip3 combinations multiply
  have body := ((run1.trans run2).trans run3).trans run4
  obtain ⟨u,eight,result,mem,final⟩ := pointAddReturn image v rc ep call machine valid fp src path body cp f4 ip4
    (fun a hit => contained a (.inr hit)) (by simpa only [Nat.add_assoc] using at4)
  refine ⟨_,u,body.trans eight,result,?_,?_⟩
  · simpa only [ProjectiveAt,MontgomeryAt,P256.Proofs.SecretKeyFromBytes.Scalar.Nat256At,mem] using value
  · exact (by simpa only [Nat.add_assoc] using final :
      P256At image v (tick+(n1+n2+n3+n4+8)) (returnBoundary s).rip (fun _ => False))

end ProvableZdr.Gate.CryptoBridge.P256Body
