import ProvableZdr.Gate.CryptoBridge.Walk.PublicNormalizationCall
import ProvableZdr.Gate.CryptoBridge.Walk.NestedSlots
import P256.Proofs.PublicPoint.Normalize.Invert.Select

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.Program P256.Proofs.Program.ScalarFrame P256.Proofs.Field P256.Proofs.PublicPoint
attribute [local instance] bodyBindings

private theorem inverseSelectMemory : NestedSlots table 1944 3352 5 0x10e96b 0x10e995 := by
  apply NestedSlots.cons (NestedSlot.store (⟨0x10e96b,9,.sib 4 none 0 (.d8 24),64,.move (.imm 0)⟩ : ScalarStore)
    (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) rfl 1920 (by decide) (by decide) (by decide)
    (fun _ _ sp => scalar_stack_address (frameOffset := 1944) (offset := 24) sp (by decide) (by decide)))
    (by exact ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩)
  apply NestedSlots.cons (NestedSlot.store (⟨0x10e974,9,.sib 4 none 0 (.d8 16),64,.move (.imm 0)⟩ : ScalarStore)
    (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) rfl 1928 (by decide) (by decide) (by decide)
    (fun _ _ sp => scalar_stack_address (frameOffset := 1944) (offset := 16) sp (by decide) (by decide)))
    (by exact ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩)
  apply NestedSlots.cons (NestedSlot.store (⟨0x10e97d,9,.sib 4 none 0 (.d8 8),64,.move (.imm 0)⟩ : ScalarStore)
    (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) rfl 1936 (by decide) (by decide) (by decide)
    (fun _ _ sp => scalar_stack_address (frameOffset := 1944) (offset := 8) sp (by decide) (by decide)))
    (by exact ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩)
  apply NestedSlots.cons (NestedSlot.store (⟨0x10e986,8,.sib 4 none 0 .none,64,.move (.imm 0)⟩ : ScalarStore)
    (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) rfl 1944 (by decide) (by decide) (by decide)
    (fun _ _ sp => scalar_stack_address (frameOffset := 1944) (offset := 0) sp (by decide) (by decide)))
    (by exact ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩)
  apply NestedSlots.cons (NestedSlot.load (⟨0x10e98e,7,.sib 4 none 0 (.d32 192),32,5⟩ : ScalarLoad)
    (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) 1752 (by decide) (by decide)
    (fun _ _ sp => scalar_stack_address (frameOffset := 1944) (offset := 192) sp (by decide) (by decide)))
    (by exact ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩)
  exact .done

private theorem inverseSelectRegisters :
    RegisterEffect.Sequence table 5 0x10e995 (fun _ => False) 0x10e9a8 (fun _ => False) := by
  repeat' first
    | exact RegisterEffect.Sequence.stop
    | apply RegisterEffect.Sequence.cons (action := .keep) (after := fun _ => False)
        (by check_register_row) (fun _ h => h)

/-- At the first inverse-selection CALL the four zero limbs, the flag byte,
and the five argument registers have already been paired on the chosen RAM. -/
theorem publicInverseSelect (select : PublicSelectRows) {w : Wrapper} (image : (operation w).2.image = .p256)
    {args : (operation w).1} {h e ret state initial f g n m start tick s t point}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (outer : Advances (returnBoundary initial) start initial s) (past : start ≤ tick)
    (path : Advances (returnBoundary initial) tick initial t)
    (base : P256At image v tick 0x10e96b (fun _ => False))
    (pre : CalleePre s (returnBoundary initial) 0x10e6f0 32 65 3352)
    (inverted : Normalize.Inverted s t (returnBoundary initial) point)
    (inside : ∀ a, (registerRegion s .rdi 65).Contains a ∨ (Stack.region s 3352).Contains a → p256Owned w e a) :
    ∃ count u, Advances (returnBoundary initial) count t u ∧ Normalize.Selected s u (returnBoundary initial) point ∧
      P256At image v (tick+count) 0x10e9ad (fun _ => False) := by
  let key := p256Key image
  have ⟨ready,_⟩ := NestedSlots.run key v rc ep call machine valid fp src outer past pre.stack
    (pre.avoids _ (by simp)) (fun a hit => inside a (.inr hit))
    (forWrapper image (fun b => NestedSlots b 1944 3352 5 0x10e96b 0x10e995) inverseSelectMemory) base
    (fun here => by
      have eq := RunResult.outOfFuel.inj (Option.some.inj (here.rawAdvances.1.symm.trans path))
      rw [eq]
      exact inverted.rsp)
  have entry := RegisterEffect.Sequence.run key v rc ep call machine valid fp src
    (forWrapper image (fun b => RegisterEffect.Sequence b 5 0x10e995 (fun _ => False) 0x10e9a8
      (fun _ => False)) inverseSelectRegisters) ready
  apply Normalize.select_inverse_tracked (atStep := fun count _ => P256At image v (tick+count) 0x10e9ad
    (fun _ => False)) pre inverted
  intro caller ten callerSP flag c push sp word rsi rdx rdi rcx validC left right
  let take := decide (point.z ≠ 0)
  have choice : (c.regValue .rcx).setWidth 8 = (if take then 1 else 0) :=
    (congrArg (BitVec.setWidth 8) rcx).trans flag
  obtain ⟨count,u,steps,frame,value,paired⟩ := NormalizeFieldSite.run .selectInverse
    (control := fun rcx => rcx.setWidth 8 = if take then 1 else 0) (select take _ _) image
    v rc ep call machine valid fp src outer (by omega) (path.trans ten) entry pre callerSP
    push validC choice left right sp word rsi rdx rdi inside
  simp only [Nat.add_assoc] at paired
  exact ⟨count,u,steps,frame,value,paired⟩

end ProvableZdr.Gate.CryptoBridge.P256Body
