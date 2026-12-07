import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.Coordinate.Blocks
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.AffineConversion
import ProvableZdr.Gate.CryptoBridge.Walk.NestedRestores
import P256.Proofs.Sec1.Decompress.Convert

namespace ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.Program P256.Proofs.Field Coordinate
attribute [local instance] bodyBindings

private theorem conversionEntry (s : RamState) : p108f70.facts.Hold s s := by
  intro f member
  simp only [p108f70,pointers08,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  all_goals first | exact (BitVec.add_zero _).symm | exact (BitVec.sub_add_cancel _ _).symm

/-- Execute all 411 instructions of the field conversion at the decoder's two coordinate calls. -/
theorem coordinateMontgomeryRows : CoordinateMontgomeryRows := by
  intro x w image args h e ret state initial f g n m tick s v key tbl inside b row
  intro rc ep call machine valid fp src entered base start reads contained
  obtain ⟨pre,input⟩ := start
  obtain ⟨t,⟨z,path,sp,word⟩,full,post,value⟩ := P256.Proofs.Sec1.Decompress.Convert.convert_correct_exact pre input
  have atStart : At image v (s := s) tick p108f70 :=
    ⟨base,fun here => by cases Option.some.inj (here.rawAdvances.1.symm.trans entered); exact conversionEntry s⟩
  have mem := operandMemory v rc ep call fp src pre reads contained
  have atRet := conversionBlock.run image v rc ep call machine valid fp src entered pre mem (Nat.le_refl _) atStart
  have doneRows := RegisterEffect.AtPC.returnWithin key v rc ep call machine valid fp src entered (by omega) pre.stack
    (fun a hit => contained a (.inr hit)) atRet.atPC (depth := 0) (target := (returnBoundary s).rip)
    (forWrapper image (fun body => ∃ r, body.lookup 0x10952c = some r ∧ r.bytes = [0xc3]) ⟨_,rfl,rfl⟩)
    (fun here => by
      cases Option.some.inj (here.rawAdvances.1.symm.trans (entered.trans path))
      exact ⟨by simpa using sp,word⟩) (by decide) (inProgram_low pre.returnInProgram)
  exact ⟨411,t,full,post,value,doneRows⟩

end ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
