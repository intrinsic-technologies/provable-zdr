import ProvableZdr.Gate.CryptoBridge.Walk.ProjectiveLoop.Double.Body
import ProvableZdr.Gate.CryptoBridge.Walk.ProjectiveLoop.Double.Prologue
import ProvableZdr.Gate.CryptoBridge.Walk.ProjectiveLoop.Double.Squares
import ProvableZdr.Gate.CryptoBridge.Walk.ProjectiveLoop.Double.Return
import ProvableZdr.Gate.CryptoBridge.Walk.ProjectiveLoop.PointDouble
import P256.Proofs.Projective.Double.Body
import P256.Proofs.Projective.Double.Store

set_option autoImplicit false
namespace ProvableZdr.Gate.CryptoBridge.P256Body.LoopWalk
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.Program P256.Proofs.Projective.Double
attribute [local instance] bodyBindings

/-- Pair all 34 field calls and the in-place coordinate stores of projective doubling. -/
theorem pointDoubleRows (multiply : Sec1.FieldMultiplyRows) : DoubleRows := by
  intro point w image args h e ret state initial f g n m tick s v key tbl inside b row
  intro rc ep call machine valid fp cursor path base start reads contained
  obtain ⟨pre,input⟩ := start
  have stk := fun a hit => contained a (.inr hit)
  have dest := fun a hit => contained a (.inl hit)
  have covered := reads _ (List.mem_cons_self ..)
  obtain ⟨_,_,_,_,_,_,p7⟩ := DoubleWalk.prologue image v rc ep call machine valid fp cursor path base pre stk
  let mark := fun n pc => P256At image v (tick+n) pc (fun _ => False)
  have squares := DoubleWalk.squareSteps image v rc ep call machine valid fp cursor path pre stk covered
  obtain ⟨n0,t,first,atT,frame,ip,coords⟩ := entry_tracked (atRow := mark) squares p7 pre input
  have ops := DoubleWalk.bodySteps image v rc ep call machine valid fp cursor path pre stk covered dest multiply
  obtain ⟨n1,u,body,atU,fu,ipU,value⟩ := body_correct_tracked ops first atT pre frame ip coords
  have through := first.trans body
  obtain ⟨z,copy,fz,ipZ,pointZ⟩ := copy_correct pre fu ipU value
  have atZ := ops.regular (off := 0x106462) (n := 24) (stop := 0x1064e5) (by decide)
    through fu (fun _ => value.rbx) atU
  obtain ⟨r,eight,result,memory,returned⟩ := DoubleWalk.returnRows image v rc ep call machine valid fp cursor path
    (through.trans copy) pre fz ipZ stk atZ
  exact ⟨n0+n1+24+8,r,(through.trans copy).trans eight,result,pointZ.of_bytes_eq (fun i hi => by rw [memory]),
    by simpa only [Nat.add_assoc] using returned⟩

end ProvableZdr.Gate.CryptoBridge.P256Body.LoopWalk
