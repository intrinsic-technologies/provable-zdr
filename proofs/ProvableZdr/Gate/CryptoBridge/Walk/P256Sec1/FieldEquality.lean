import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.FieldEqualityPrefix
import ProvableZdr.Gate.CryptoBridge.Walk.NestedChoice

namespace ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.Program P256.Proofs.Field
attribute [local instance] bodyBindings

private def ComparisonSite.jumpDisp : ComparisonSite → BitVec 64 | .scalar => 0x5d92 | .field => 0x4c62

/-- Mask the comparison result and tail-jump through the choice byte function. -/
theorem comparisonTail (site : ComparisonSite) {w : Wrapper} (image : (operation w).2.image = .p256)
    {args : (operation w).1} {h e ret state initial f g n m tick s}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (entered : Advances (returnBoundary initial) tick initial s)
    (pre : CalleePre s (returnBoundary initial) (site.addr 0) 32 32 32)
    (stack : ∀ a, (Stack.region s 32).Contains a → p256Owned w e a)
    (saved : ∃ q, Advances (returnBoundary initial) 53 s q ∧ stackPtr q = stackPtr s-8)
    (jumped : ∃ d, Advances (returnBoundary initial) 55 s d ∧ d.RIP = 0x119070 ∧ stackPtr d = stackPtr s ∧
      stackTop d = (returnBoundary s).rip ∧ P256.Proofs.SecretKeyFromBytes.ChoicePositions (returnBoundary initial) d)
    (afterCall : P256At image v (tick+51) (site.addr 19)) :
    P256At image v (tick+60) (returnBoundary s).rip (fun _ => False) := by
  let key := p256Key image
  obtain ⟨q,atQ,spQ⟩ := saved
  obtain ⟨d,atD,ipD,spD,topD,marks⟩ := jumped
  have mask : P256At image v (tick+52) (site.addr 21) GuardOp.live := afterCall.step key v rc ep call machine valid fp src
    (forWrapper image (fun tbl => RegisterEffect.Registered tbl (site.addr 19) (site.addr 21) (.write GuardOp.live))
      (by cases site <;> check_register_row)) (fun _ h => h)
  have move : P256At image v (tick+53) (site.addr 24) GuardOp.live := mask.step key v rc ep call machine valid fp src
    (forWrapper image (fun tbl => RegisterEffect.Registered tbl (site.addr 21) (site.addr 24) .keep) (by cases site <;> check_register_row)) (fun _ h => h)
  have pop := RegisterEffect.AtPC.popWithin key v rc ep call machine valid fp src entered (by omega)
    pre.stack stack move (depth := 0)
    (forWrapper image (fun tbl => StackPop.Registered tbl (site.addr 24) 1 0) (by cases site <;> exact StackRow.register rfl rfl rfl))
    (fun here => by cases Option.some.inj (here.rawAdvances.1.symm.trans (entered.trans atQ)); exact spQ) (by decide)
  have atJump := pop.1
  rw [show site.addr 24 + 1#64 = site.addr 25 by cases site <;> rfl] at atJump
  have jump : P256At image v (tick+55) 0x119070 GuardOp.live := atJump.guardTo key v rc ep call machine valid fp src
    (forWrapper image (fun tbl => GuardOp.Registered tbl (site.addr 25) (.branch .jump 5 site.jumpDisp))
      (by cases site <;> exact GuardOp.register rfl ⟨by decide,by decide⟩ rfl rfl)) ⟨d,entered.trans atD,ipD⟩
  have finish := choiceBodyRows image v rc ep call machine valid fp src entered (by omega) (entered.trans atD)
    pre stack (depth := 0) (by simpa using spD) topD (by decide) (inProgram_low pre.returnInProgram) marks jump
  exact finish

/-- Pair the complete field comparison, including the tail jump through the choice-byte routine. -/
theorem fieldEqualityRows : FieldEqualityRows := by
  intro x y w image args h e ret state initial f g n m tick s v key tbl inside b row
  intro rc ep call machine valid fp src entered base start reads contained
  obtain ⟨pre,left,right⟩ := start
  have stack := fun a hit => contained a (.inr hit)
  have afterCall := fieldEqualityPrefix image v rc ep call machine valid fp src entered base pre right left
    (reads _ (by simp)) (reads _ (by simp)) stack
  obtain ⟨t,⟨q,_,atQ,spQ,_,_⟩,jumped,full,post,result⟩ :=
    P256.Proofs.Sec1.Affine.Uncompressed.Curve.Equality.field_equal_correct_exact pre right left
  have finish := comparisonTail .field image v rc ep call machine valid fp src entered pre stack ⟨q,atQ,spQ⟩ jumped afterCall
  exact ⟨60,t,full,post,result,finish⟩

end ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
