import ProvableZdr.Gate.CryptoBridge.Walk.PublicPointLoopCall
import P256.Proofs.PublicPoint.Normalize.Invert.Call

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs P256.Proofs.Field P256.Proofs.Program P256.Proofs.PublicPoint
attribute [local instance] bodyBindings

/-- Both ECDH and the public-key wrapper use this field inverse and its
trailing nonzero byte. -/
abbrev PublicInverseRows : Prop :=
  ∀ z : Nat, NestedRows 0x114090 40 880 (fun c => [registerRegion c .rsi 32])
    (fun c b => CalleePre c b 0x114090 32 40 880 ∧ MontgomeryAt c (c.regValue .rsi) z)
    (fun c u => Normalize.InverseOutput z u (c.regValue .rdi))

private theorem inverseRegisters : RegisterEffect.Sequence table 3 0x10e953 (fun _ => False)
    0x10e966 (fun _ => False) := by
  apply RegisterEffect.Sequence.cons (target := 0x10e95b) (after := fun _ => False)
    (action := .keep) (by check_register_row) (fun _ h => h)
  apply RegisterEffect.Sequence.cons (target := 0x10e963) (after := fun _ => False)
    (action := .keep) (by check_register_row) (fun _ h => h)
  apply RegisterEffect.Sequence.cons (target := 0x10e966) (after := fun _ => False)
    (action := .keep) (by check_register_row) (fun _ h => h)
  exact .stop

/-- Continue from the projective loop through the inverse of the selected
point's z-coordinate. The direct CALL writes to the stack at depth 1952. -/
theorem publicPointInverse (inverse : PublicInverseRows) {w : Wrapper} (image : (operation w).2.image = .p256)
    {args : (operation w).1} {h e ret state initial f g n m start tick s t d}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (outer : Advances (returnBoundary initial) start initial s) (past : start ≤ tick)
    (path : Advances (returnBoundary initial) tick initial t)
    (base : P256At image v tick 0x10e953 (fun _ => False))
    (pre : CalleePre s (returnBoundary initial) 0x10e6f0 32 65 3352)
    (result : Multiplied s t (returnBoundary initial) d)
    (inside : ∀ a, (Stack.region s 3352).Contains a → p256Owned w e a) :
    ∃ count u, Advances (returnBoundary initial) count t u ∧
      Normalize.Inverted s u (returnBoundary initial)
        (Projective.Multiply.model Projective.Multiply.Machine.Basepoint.basePoint d) ∧
      P256At image v (tick+count) 0x10e96b (fun _ => False) := by
  let key := p256Key image
  have atCall := RegisterEffect.Sequence.run key v rc ep call machine valid fp src
    (forWrapper image (fun body => RegisterEffect.Sequence body 3 0x10e953 (fun _ => False) 0x10e966
      (fun _ => False)) inverseRegisters) base
  apply Normalize.invert_tracked pre result
  intro a c three one held sp si di cp scalar
  have pages : (Stack.region s 3352).Avoids P256.Spec.Program.Routines.InPageTables :=
    fun a ha hp => pre.avoids _ (by simp) a ha (.inr hp)
  have slot {r p k} (here : KeyReach (keyBodyTable w key) (p256Owned w e) (returnBoundary initial) v.watch
      initial (runnerRAM v) e.after (tick+3) r p k) : stackPtr r = stackPtr s-1944 := by
    have eq := RunResult.outOfFuel.inj (Option.some.inj (here.rawAdvances.1.symm.trans (path.trans three)))
    rw [eq]
    rw [← (callEffect_stack held).2,sp]
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    rfl
  obtain ⟨entered,_⟩ := StackPush.pushWithin key v rc ep call machine valid fp src outer pre.stack pages inside
    atCall (depth := 1944) (@slot)
    (forWrapper image (fun b => StackPush.Registered b 0x10e966 0x114090 (.imm 0x10e96b))
      (StackPush.register rfl rfl rfl)) (by omega) (by decide) (by decide)
  have covered := ownedRegisterCovers w v rc ep call fp src cp.inputBounded
    (fun a hit => inside a (nestedRegisterRegion pre.stack si (by decide) (by decide) hit))
  obtain ⟨count,u,run,frame,value,returned⟩ := inverse _ w image args v rc ep call machine valid fp src
    ((path.trans three).trans one) entered ⟨cp,scalar⟩ (by simpa using covered)
    (fun a hit => inside a (by
      rcases hit with out | stk
      · exact nestedRegisterRegion pre.stack di (by decide) (by decide) out
      · exact nestedSubframe pre.stack sp (by decide) stk))
  have retPC : (returnBoundary c).rip = 0x10e96b := (callEffect_stack held).1
  rw [retPC] at returned
  refine ⟨count,u,run,frame,value,?_⟩
  have ticks : tick + (4 + count) = tick + 3 + 1 + count := by omega
  rw [ticks]
  exact returned

end ProvableZdr.Gate.CryptoBridge.P256Body
