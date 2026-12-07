import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.AffineDispatch
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.AffineParse
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.AffineEquationEvaluation
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.AffineEqualityCall
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.AffineValidated
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.AffineOutputSetup
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.AffineTransfer
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.AffineReturn

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open Prelude P256.Proofs.Program
attribute [local instance] bodyBindings

/-- Both uncompressed callers observe the same 65-byte format. The returned
validity and coordinates come from the two parsed strings and their P-256
equation, including the rejected encodings. -/
theorem uncompressedAffineRows (convert : Sec1.CoordinateMontgomeryRows) (select : Sec1.FieldSelectRows)
    (multiply : Sec1.FieldMultiplyRows) (add : Sec1.FieldAdditionRows) (equal : Sec1.FieldEqualityRows) :
    UncompressedAffineRows := by
  intro bytes size tag w image args h e ret state initial f g n m j s v
  dsimp only
  let key : (operation w).2.image ≠ .aesGcm := fun h => by simp [image] at h
  intro rc ep call machine valid fp src entered base pre watched allowed
  have read := watched (registerRegion s .rsi 65) (by simp)
  have stack (a) (hit : (Stack.region s 3360).Contains a) := allowed a (.inr hit)
  have output (a) (hit : (registerRegion s .rdi 80).Contains a) := allowed a (.inl hit)
  obtain ⟨a,route,sa,ipa,pa⟩ := Sec1.affineDispatchExact image key v rc ep call machine valid fp src entered base pre tag read stack
  have toA := entered.trans route
  obtain ⟨np,b,parse,sb,pb⟩ := Sec1.affineParse convert select image key v rc ep call machine valid fp src
    entered pre read stack (by omega) toA sa size ipa pa
  have toB := toA.trans parse
  obtain ⟨ne,c,arithmetic,sc,pc⟩ := Sec1.affineEquation multiply add image key v rc ep call machine valid fp src
    entered (by omega) toB pre stack sb pb
  have toC := toB.trans arithmetic
  obtain ⟨nc,d,compare,sd,pd⟩ := Sec1.affineCompare equal image key v rc ep call machine valid fp src
    entered (by omega) toC pre stack sc pc
  have toD := toC.trans compare
  obtain ⟨e',test,se,pe⟩ := Sec1.affineValidated image key v rc ep call machine valid fp src
    entered (by omega) toD pre stack sd pd
  have toE := toD.trans test
  obtain ⟨f',prepare,sf,pf⟩ := Sec1.affineOutputPrepared image key v rc ep call machine valid fp src
    entered (by omega) toE pre stack se pe
  have toF := toE.trans prepare
  obtain ⟨ns,g',choose,sg,pg⟩ := Sec1.affineOutputSelected select image key v rc ep call machine valid fp src
    entered (by omega) toF pre stack sf pf
  have toG := toF.trans choose
  obtain ⟨z,copy,sz,ipz,point,pz⟩ := Sec1.affineOutputTransfer image key v rc ep call machine valid fp src
    entered (by omega) toG pre stack output size tag sg pg
  have body := ((((((route.trans parse).trans arithmetic).trans compare).trans test).trans prepare).trans choose).trans copy
  obtain ⟨u,nine,res,mem,pu⟩ := Sec1.affineReturn image key v rc ep call machine valid fp src entered (by omega)
    pre.toCalleePre stack (toG.trans copy) ⟨_,body⟩ sz ipz pz
  exact ⟨_,u,body.trans nine,res,point.of_bytes_eq (fun _ _ => congrArg (fun a : Ram => a[_]?) mem),
    by simpa only [Nat.add_assoc] using pu⟩

end ProvableZdr.Gate.CryptoBridge.P256Body
