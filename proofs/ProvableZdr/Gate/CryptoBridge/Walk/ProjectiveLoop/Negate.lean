import P256.Proofs.Projective.Multiply.Machine.Lookup.Negate.Correct
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Providers.DirectJump
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Providers.PointAdd.Subtract.Body

set_option autoImplicit false
namespace ProvableZdr.Gate.CryptoBridge.P256Body.LoopWalk
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Spec P256.Proofs.Program P256.Proofs.Field P256.Proofs.Projective.Multiply.Machine.Lookup.Negate
attribute [local instance] bodyBindings

abbrev NegateRows : Prop := ∀ x, NestedRows 0x1137d0 32 24 (fun s => [registerRegion s .rsi 32])
  (fun s b => CalleePre s b 0x1137d0 32 32 24 ∧ MontgomeryAt s (s.regValue .rsi) x)
  (fun s t => MontgomeryAt t (s.regValue .rdi) ((Operations.domain.p-x)%Operations.domain.p))

/-- The negation tail-call subtracts the input from the measured zero constant. -/
theorem negateRows : NegateRows := by
  intro x w image args h e ret state initial f g n m tick s v key body inside b atRow
  intro rc ep call machine valid fp src entered base hp reads writes
  obtain ⟨pre,input⟩ := hp
  have move : atRow (tick+1) 0x1137d3 (fun _ => False) :=
    base.step key v rc ep call machine valid fp src
      (forWrapper image (fun tbl => RegisterEffect.Registered tbl 0x1137d0 0x1137d3 .keep)
        (by check_register_row)) (fun _ hf => hf)
  have zero : atRow (tick+2) 0x1137da (fun _ => False) :=
    move.step key v rc ep call machine valid fp src
      (forWrapper image (fun tbl => RegisterEffect.Registered tbl 0x1137d3 0x1137da .keep)
        (by check_register_row)) (fun _ hf => hf)
  have jump : atRow (tick+3) 0x113f20 (fun _ => False) :=
    EcdhProvider.jump image v rc ep call machine valid fp src (pc := 0x1137da) (disp := 1857)
      (GuardOp.register rfl ⟨by decide,by decide⟩ rfl rfl) zero
  obtain ⟨t,three,child,left,right,si,dx,di,sp,retEq,lift⟩ := negate_entry pre input
  have loaded : Program.Routines.ProgramLoaded initial := by
    have saved := keyLoadedAtEntry valid
    cases w <;> first | exact saved | contradiction
  have watched : v.Covers (registerRegion t .rsi 32) := by
    simp only [registerRegion,si,EntryView.Covers]
    intro i
    have bound : i.val < 32 := i.isLt
    have byte := loaded _ _ (zero_byte bound)
    change v.watch (BitVec.ofNat 64 (0x202620+i.val))
    rw [BitVec.ofNat_add]
    change v.watch ((0x202620 : BitVec 64)+BitVec.ofNat 64 i.val)
    have small : ((0x202620 : BitVec 64)+BitVec.ofNat 64 i.val).toNat = 0x202620+i.val := by
      rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i.val < 2^64),
        Nat.mod_eq_of_lt (by change 0x202620+i.val < 2^64; omega)]
      rfl
    exact fp.ram _ (by rw [small]; omega) (.inr (by rw [small]; omega)) (congrArg Option.isSome byte)
  obtain ⟨u,run,result,value,arrived⟩ := PointAdd.fieldSubtractBodyRowsExact 0 x w image args v
    rc ep call machine valid fp src (entered.trans three) jump child left right watched
    (by simpa only [registerRegion,dx] using reads _ (List.mem_cons_self ..))
    (by simpa only [registerRegion,Stack.region,di,sp] using writes)
  exact ⟨97,u,three.trans run,lift u result,by simpa only [Nat.zero_add,di] using value,
    by simpa only [retEq,Nat.add_assoc,Nat.reduceAdd] using arrived⟩

end ProvableZdr.Gate.CryptoBridge.P256Body.LoopWalk
