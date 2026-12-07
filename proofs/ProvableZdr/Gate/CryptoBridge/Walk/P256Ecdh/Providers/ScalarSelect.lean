import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Registers.Select.Blocks
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.SelectReturn
import ProvableZdr.Gate.CryptoBridge.Walk.NestedRestores
import P256.Proofs.Scalar.Select.Correct

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.Program EcdhRegisters EcdhRegisters.Select
open Sec1.Coordinate (At)
attribute [local instance] bodyBindings

private theorem calleeEntry (s : RamState) : p113260.facts.Hold s s := by
  intro f member
  simp only [p113260,pointers05,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  all_goals first | exact (BitVec.add_zero _).symm | exact (BitVec.sub_add_cancel _ _).symm

theorem ecdhScalarSelectRows : EcdhScalarSelectRows := by
  intro x w image args h e ret state initial f g n m tick s v key tbl inside b row
  intro rc ep call machine valid fp src entered base start reads contained
  obtain ⟨pre,readable,apart,input,choice⟩ := start
  obtain ⟨t,⟨z,path,sp,word⟩,full,post,value⟩ := P256.Proofs.Scalar.Select.correct_exact pre readable apart input choice
  have atStart : At image v (s := s) tick p113260 :=
    ⟨base,fun here => by cases Option.some.inj (here.rawAdvances.1.symm.trans entered); exact calleeEntry s⟩
  have mem := calleeMemory (l := layout) v rc ep call fp src pre (by decide) (reads _ (by simp [layout]))
    (fun _ => ⟨readable,reads _ (by simp [layout])⟩) contained
  have atRet := bodyBlock.run image v rc ep call machine valid fp src entered mem (Nat.le_refl _) atStart
  have doneRows := RegisterEffect.AtPC.returnWithin key v rc ep call machine valid fp src entered (by omega) pre.stack
    (fun a hit => contained a (.inr hit)) atRet.atPC (depth := 0) (target := (returnBoundary s).rip)
    (forWrapper image (fun body => ∃ r, body.lookup 0x1132ba = some r ∧ r.bytes = [0xc3]) ⟨_,rfl,rfl⟩)
    (fun here => by
      cases Option.some.inj (here.rawAdvances.1.symm.trans (entered.trans path))
      exact ⟨by simpa using sp,word⟩) (by decide) (inProgram_low pre.returnInProgram)
  exact ⟨27,t,full,post,value,doneRows⟩

end ProvableZdr.Gate.CryptoBridge.P256Body
