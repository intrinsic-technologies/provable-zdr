import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Radix.Recenter
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Radix.Copy
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Registers.RadixStart.Blocks
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Registers.RadixReturn.Blocks
import ProvableZdr.Gate.CryptoBridge.Walk.NestedRestores
import P256.Proofs.Projective.Multiply.Machine.Radix.Start
import P256.Proofs.Projective.Multiply.Machine.Radix.Nibbles
import P256.Proofs.Projective.Multiply.Machine.Radix.Return
import ProvableZdr.Gate.CryptoBridge.Walk.P256Nested
import P256.Proofs.Projective.Multiply.Machine.Radix.Interface

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Prelude X86 X86.Machine X86.UserProcess X86Proofs P256.Proofs P256.Proofs.Program
open P256.Proofs.Projective.Multiply
attribute [local instance] bodyBindings

abbrev EcdhRadixRows : Prop :=
  ∀ d : Nat, NestedRows 0x10b720 65 136 (fun a => [registerRegion a .rsi 32])
    (fun a b => CalleePre a b 0x10b720 32 65 136 ∧ SecretKeyFromBytes.Scalar.Nat256At a (a.regValue .rsi) d)
    (fun a u => Bytes u.external (a.regValue .rdi) 65 (fun i => UInt8.ofBitVec (ProjectiveRadix.digitByte d i)))

open Proof Proof.Crypto Spec Spec.Gate LinuxUser LinuxUserProofs
open EcdhRegisters
open Sec1.Coordinate (At)
open Projective.Multiply.Machine.Radix

private theorem radixEntry (s : RamState) : RadixStart.p10b720.facts.Hold s s := by
  intro f member
  simp only [RadixStart.p10b720,RadixStart.pointers02,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl
  all_goals first | exact (BitVec.add_zero _).symm | exact (BitVec.sub_add_cancel _ _).symm

private theorem radixCopyReturn {s c : RamState} (sp : stackPtr c = stackPtr s-120) :
    RadixReturn.p10ba7f.facts.Hold s c := by
  intro f member
  simp only [RadixReturn.p10ba7f,RadixReturn.pointers01,List.mem_cons,List.not_mem_nil,or_false] at member
  subst f
  change stackPtr c = stackPtr s-160#64+40#64
  rw [sp]; simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]; rfl

/-- Serialize the scalar, recenter its 64 nibbles in 32 rounds, and copy all 65 signed digits. -/
theorem ecdhRadixRows : EcdhRadixRows := by
  intro d w image args h e ret state initial f g n m tick s v key tbl inside b row
  intro rc ep call machine valid fp src entered base start reads contained
  obtain ⟨pre,input⟩ := start
  have atStart : At image v (s := s) tick RadixStart.p10b720 :=
    ⟨base,fun here => by cases Option.some.inj (here.rawAdvances.1.symm.trans entered); exact radixEntry s⟩
  have mem := calleeMemory (l := RadixStart.layout) v rc ep call fp src pre (by decide)
    (reads _ (by simp [RadixStart.layout])) (fun h => False.elim (Nat.not_lt_zero _ h)) contained
  have atLoop := RadixStart.bodyBlock.run image v rc ep call machine valid fp src entered mem (Nat.le_refl _) atStart
  obtain ⟨t,setup,st,ip,out⟩ := start_correct_exact pre input
  obtain ⟨a,nibbles,na,ag⟩ := nibbles_correct_exact pre st.toState ip st.encoded st.last
  have toLoop := setup.trans nibbles
  obtain ⟨u,rounds,digits,frame,atCopy⟩ := RadixWalk.recenterRows image v rc ep call machine valid fp src
    entered pre mem (by omega) (entered.trans toLoop) na atLoop.atPC
  have dst : u.regValue .rbx = s.regValue .rdi :=
    ((ag.trans frame).read (n := 64) (r := 3) (by simp [digitComponents])).trans out
  obtain ⟨c,k,copy,after,sc,ipc,dc,bytes⟩ := RadixWalk.copyRows image key v rc ep call machine valid fp src
    ((entered.trans toLoop).trans rounds) pre contained digits dst atCopy
  have body : Advances (returnBoundary initial) (798+k) s c := (toLoop.trans rounds).trans copy
  have aligned := entered.trans body
  have returned : At image v (s := s) (tick+(798+k)) RadixReturn.p10ba7f := by
    constructor
    · change P256At image v (tick+798+k) 0x10ba7f (fun _ => False) at after
      change P256At image v (tick+(798+k)) 0x10ba7f (fun _ => False)
      simpa only [Nat.add_assoc] using after
    · intro r p q here
      cases Option.some.inj (here.rawAdvances.1.symm.trans aligned)
      exact radixCopyReturn sc.rsp
  have atRet := RadixReturn.bodyBlock.run image v rc ep call machine valid fp src entered mem (by omega) returned
  obtain ⟨final,⟨z,path,sp,word⟩,full,post,same,_⟩ := radix_return_exact pre sc body ipc dc
  have mark : Advances (returnBoundary initial) (tick+(798+k)+3) initial z := by
    simpa only [Nat.add_assoc] using entered.trans path
  have doneRows := RegisterEffect.AtPC.returnWithin key v rc ep call machine valid fp src entered (by omega) pre.stack
    (fun addr hit => contained addr (.inr hit)) atRet.atPC (depth := 0) (target := (returnBoundary s).rip)
    (forWrapper image (fun body => ∃ r, body.lookup 0x10ba87 = some r ∧ r.bytes = [0xc3]) ⟨_,rfl,rfl⟩)
    (fun here => by
      cases Option.some.inj (here.rawAdvances.1.symm.trans mark)
      exact ⟨by simpa using sp,word⟩) (by decide) (inProgram_low pre.returnInProgram)
  refine ⟨798+k+4,final,full,post,?_,?_⟩
  · change Bytes final.external _ _ _
    rw [same]
    exact bytes
  · change P256At image v (tick+(798+k)+4) (returnBoundary s).rip (fun _ => False) at doneRows
    change P256At image v (tick+(798+k+4)) (returnBoundary s).rip (fun _ => False)
    simpa only [Nat.add_assoc] using doneRows

end ProvableZdr.Gate.CryptoBridge.P256Body
