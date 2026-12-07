import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Registers.DecodePrefix.Blocks
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Registers.DecodeSuffix.Blocks
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.ScalarCall
import ProvableZdr.Gate.CryptoBridge.Walk.NestedChoice
import P256.Proofs.Generate.Scalar.Correct

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.Program EcdhRegisters
open Sec1.Coordinate (At)
attribute [local instance] bodyBindings

private theorem decoderEntry (s : RamState) : DecodePrefix.p112ed0.facts.Hold s s := by
  intro f member
  simp only [DecodePrefix.p112ed0,DecodePrefix.pointers07,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl
  all_goals first | exact (BitVec.add_zero _).symm | exact (BitVec.sub_add_cancel _ _).symm

private theorem decoderResume {s a : RamState} (sp : stackPtr a = stackPtr s-56) (out : a.regValue .rbx = s.regValue .rdi) :
    DecodeSuffix.p112fab.facts.Hold s a := by
  intro f member
  simp only [DecodeSuffix.p112fab,DecodeSuffix.pointers00,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl
  · exact out.trans (BitVec.add_zero _).symm
  · change stackPtr a = stackPtr s - 160#64 + 104#64
    rw [sp]
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]; rfl

theorem ecdhScalarDecodeRows : EcdhScalarRows := by
  intro bytes w image args h e ret state initial f g n m tick s v key tbl inside b row
  intro rc ep call machine valid fp src entered base start reads contained
  obtain ⟨pre,input⟩ := start
  obtain ⟨u,marks,full,post,value⟩ := P256.Proofs.Generate.Scalar.from_repr_correct_exact pre input
  have atStart : At image v (s := s) tick DecodePrefix.p112ed0 :=
    ⟨base,fun here => by cases Option.some.inj (here.rawAdvances.1.symm.trans entered); exact decoderEntry s⟩
  have mem := calleeMemory (l := DecodePrefix.layout) v rc ep call fp src pre (by decide)
    (reads _ (by simp [DecodePrefix.layout])) (fun h => False.elim (Nat.not_lt_zero _ h)) contained
  have atCall := DecodePrefix.bodyBlock.run image v rc ep call machine valid fp src entered mem (Nat.le_refl _) atStart
  obtain ⟨t,toCall,sp,mark⟩ := marks.choice
  have after := nestedChoice image v rc ep call machine valid fp src entered (by omega) (entered.trans toCall) pre
    (fun a hit => contained a (.inr hit)) (depth := 56) sp (by decide) (by decide) (pc := 0x112fa6)
    (by decide) (StackPush.register rfl rfl rfl) mark atCall.atPC
  obtain ⟨a,toA,spA,outA⟩ := marks.resumed
  have resumed : At image v (s := s) (tick+64) DecodeSuffix.p112fab :=
    ⟨after,fun here => by cases Option.some.inj (here.rawAdvances.1.symm.trans (entered.trans toA)); exact decoderResume spA outA⟩
  have atRet := DecodeSuffix.bodyBlock.run image v rc ep call machine valid fp src entered mem (by omega) resumed
  obtain ⟨z,toRet,spZ,word⟩ := marks.beforeRet
  have doneRows := RegisterEffect.AtPC.returnWithin key v rc ep call machine valid fp src entered (by omega) pre.stack
    (fun a hit => contained a (.inr hit)) atRet.atPC (depth := 0) (target := (returnBoundary s).rip)
    (forWrapper image (fun body => ∃ r, body.lookup 0x112fcd = some r ∧ r.bytes = [0xc3]) ⟨_,rfl,rfl⟩)
    (fun here => by
      cases Option.some.inj (here.rawAdvances.1.symm.trans (entered.trans toRet))
      exact ⟨by simpa using spZ,word⟩) (by decide) (inProgram_low pre.returnInProgram)
  exact ⟨77,u,full,post,value,doneRows⟩

end ProvableZdr.Gate.CryptoBridge.P256Body
