import ProvableZdr.Gate.CryptoBridge.Walk.PublicNormalizationCall
import ProvableZdr.Gate.CryptoBridge.Walk.NestedSlots
import P256.Proofs.PublicPoint.Normalize.Coordinates

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.Program P256.Proofs.Program.ScalarFrame P256.Proofs.Field P256.Proofs.PublicPoint
attribute [local instance] bodyBindings

/-- The field multiplier interface shared with the SEC1 curve-equation check. -/
abbrev PublicMultiplyRows : Prop :=
  ∀ x y : Nat, NestedRows 0x113890 32 280
    (fun c => [registerRegion c .rsi 32, registerRegion c .rdx 32])
    (fun c b => BinaryFieldPre c b 0x113890 280 ∧ True ∧
      MontgomeryAt c (c.regValue .rsi) x ∧ MontgomeryAt c (c.regValue .rdx) y)
    (fun c u => MontgomeryAt u (c.regValue .rdi) (x*y % P256.Spec.Operations.domain.p))

private theorem xCoordinateCopy : NestedSlots table 1944 3352 8 0x10e9ad 0x10e9e1 := by
  apply NestedSlots.cons (NestedSlot.load (⟨0x10e9ad,5,.sib 4 none 0 (.d8 88),64,0⟩ : ScalarLoad)
    (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) 1856 (by decide) (by decide)
    (fun _ _ sp => scalar_stack_address (frameOffset := 1944) (offset := 88) sp (by decide) (by decide)))
    (by exact ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩)
  apply NestedSlots.cons (NestedSlot.store (⟨0x10e9b2,8,.sib 4 none 0 (.d32 288),64,.move (.reg 0)⟩ : ScalarStore)
    (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) rfl 1656 (by decide) (by decide) (by decide)
    (fun _ _ sp => scalar_stack_address (frameOffset := 1944) (offset := 288) sp (by decide) (by decide)))
    (by exact ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩)
  apply NestedSlots.cons (NestedSlot.load (⟨0x10e9ba,5,.sib 4 none 0 (.d8 80),64,0⟩ : ScalarLoad)
    (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) 1864 (by decide) (by decide)
    (fun _ _ sp => scalar_stack_address (frameOffset := 1944) (offset := 80) sp (by decide) (by decide)))
    (by exact ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩)
  apply NestedSlots.cons (NestedSlot.store (⟨0x10e9bf,8,.sib 4 none 0 (.d32 280),64,.move (.reg 0)⟩ : ScalarStore)
    (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) rfl 1664 (by decide) (by decide) (by decide)
    (fun _ _ sp => scalar_stack_address (frameOffset := 1944) (offset := 280) sp (by decide) (by decide)))
    (by exact ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩)
  apply NestedSlots.cons (NestedSlot.load (⟨0x10e9c7,5,.sib 4 none 0 (.d8 64),64,0⟩ : ScalarLoad)
    (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) 1880 (by decide) (by decide)
    (fun _ _ sp => scalar_stack_address (frameOffset := 1944) (offset := 64) sp (by decide) (by decide)))
    (by exact ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩)
  apply NestedSlots.cons (NestedSlot.load (⟨0x10e9cc,5,.sib 4 none 0 (.d8 72),64,1⟩ : ScalarLoad)
    (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) 1872 (by decide) (by decide)
    (fun _ _ sp => scalar_stack_address (frameOffset := 1944) (offset := 72) sp (by decide) (by decide)))
    (by exact ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩)
  apply NestedSlots.cons (NestedSlot.store (⟨0x10e9d1,8,.sib 4 none 0 (.d32 272),64,.move (.reg 1)⟩ : ScalarStore)
    (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) rfl 1672 (by decide) (by decide) (by decide)
    (fun _ _ sp => scalar_stack_address (frameOffset := 1944) (offset := 272) sp (by decide) (by decide)))
    (by exact ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩)
  apply NestedSlots.cons (NestedSlot.store (⟨0x10e9d9,8,.sib 4 none 0 (.d32 264),64,.move (.reg 0)⟩ : ScalarStore)
    (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) rfl 1680 (by decide) (by decide) (by decide)
    (fun _ _ sp => scalar_stack_address (frameOffset := 1944) (offset := 264) sp (by decide) (by decide)))
    (by exact ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩)
  exact .done

private theorem xProductArguments :
    RegisterEffect.Sequence table 4 0x10e9e1 (fun _ => False) 0x10e9f7 (fun _ => False) := by
  repeat' first
    | exact RegisterEffect.Sequence.stop
    | apply RegisterEffect.Sequence.cons (action := .keep) (after := fun _ => False)
        (by check_register_row) (fun _ h => h)

/-- Pair the four limb copies and the argument setup with the selected field
multiplication, including its first return to the public-point routine. -/
theorem publicXProduct (multiply : PublicMultiplyRows) {w : Wrapper} (image : (operation w).2.image = .p256)
    {args : (operation w).1} {h e ret state initial f g n m start tick s t point}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (outer : Advances (returnBoundary initial) start initial s) (past : start ≤ tick)
    (path : Advances (returnBoundary initial) tick initial t)
    (base : P256At image v tick 0x10e9ad (fun _ => False))
    (pre : CalleePre s (returnBoundary initial) 0x10e6f0 32 65 3352)
    (coordinate : Normalize.Selected s t (returnBoundary initial) point)
    (inside : ∀ a, (registerRegion s .rdi 65).Contains a ∨ (Stack.region s 3352).Contains a → p256Owned w e a) :
    ∃ count u, Advances (returnBoundary initial) count t u ∧ Normalize.Coordinates.XProduct s u (returnBoundary initial) point ∧
      P256At image v (tick+count) 0x10e9fc (fun _ => False) := by
  let key := p256Key image
  obtain ⟨copied,_⟩ := NestedSlots.run key v rc ep call machine valid fp src outer past pre.stack
    (pre.avoids _ (by simp)) (fun a hit => inside a (.inr hit))
    (forWrapper image (fun b => NestedSlots b 1944 3352 8 0x10e9ad 0x10e9e1) xCoordinateCopy) base
    (fun here => by
      have eq := RunResult.outOfFuel.inj (Option.some.inj (here.rawAdvances.1.symm.trans path))
      rw [eq]
      exact coordinate.rsp)
  have argsReady := RegisterEffect.Sequence.run key v rc ep call machine valid fp src
    (forWrapper image (fun b => RegisterEffect.Sequence b 4 0x10e9e1 (fun _ => False) 0x10e9f7
      (fun _ => False)) xProductArguments) copied
  apply Normalize.Coordinates.x_product_tracked
    (atStep := fun count _ => P256At image v (tick+count) 0x10e9fc (fun _ => False)) pre coordinate
  intro caller setup callerSP c push calleeSP word rsi rdx rdi _ nested left right
  obtain ⟨count,u,steps,frame,value,paired⟩ := NormalizeFieldSite.run .multiplyX
    (control := fun _ => True) (multiply _ _) image v rc ep call machine valid fp src outer (by omega)
    (path.trans setup) argsReady pre callerSP push nested trivial left right calleeSP word rsi rdx rdi inside
  simp only [Nat.add_assoc] at paired
  exact ⟨count,u,steps,frame,value,paired⟩

private theorem yCoordinateCopy : NestedSlots table 1944 3352 8 0x10e9fc 0x10ea30 := by
  apply NestedSlots.cons (NestedSlot.load (⟨0x10e9fc,5,.sib 4 none 0 (.d8 120),64,0⟩ : ScalarLoad)
    (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) 1824 (by decide) (by decide)
    (fun _ _ sp => scalar_stack_address (frameOffset := 1944) (offset := 120) sp (by decide) (by decide)))
    (by exact ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩)
  apply NestedSlots.cons (NestedSlot.store (⟨0x10ea01,8,.sib 4 none 0 (.d32 288),64,.move (.reg 0)⟩ : ScalarStore)
    (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) rfl 1656 (by decide) (by decide) (by decide)
    (fun _ _ sp => scalar_stack_address (frameOffset := 1944) (offset := 288) sp (by decide) (by decide)))
    (by exact ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩)
  apply NestedSlots.cons (NestedSlot.load (⟨0x10ea09,5,.sib 4 none 0 (.d8 112),64,0⟩ : ScalarLoad)
    (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) 1832 (by decide) (by decide)
    (fun _ _ sp => scalar_stack_address (frameOffset := 1944) (offset := 112) sp (by decide) (by decide)))
    (by exact ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩)
  apply NestedSlots.cons (NestedSlot.store (⟨0x10ea0e,8,.sib 4 none 0 (.d32 280),64,.move (.reg 0)⟩ : ScalarStore)
    (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) rfl 1664 (by decide) (by decide) (by decide)
    (fun _ _ sp => scalar_stack_address (frameOffset := 1944) (offset := 280) sp (by decide) (by decide)))
    (by exact ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩)
  apply NestedSlots.cons (NestedSlot.load (⟨0x10ea16,5,.sib 4 none 0 (.d8 96),64,0⟩ : ScalarLoad)
    (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) 1848 (by decide) (by decide)
    (fun _ _ sp => scalar_stack_address (frameOffset := 1944) (offset := 96) sp (by decide) (by decide)))
    (by exact ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩)
  apply NestedSlots.cons (NestedSlot.load (⟨0x10ea1b,5,.sib 4 none 0 (.d8 104),64,1⟩ : ScalarLoad)
    (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) 1840 (by decide) (by decide)
    (fun _ _ sp => scalar_stack_address (frameOffset := 1944) (offset := 104) sp (by decide) (by decide)))
    (by exact ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩)
  apply NestedSlots.cons (NestedSlot.store (⟨0x10ea20,8,.sib 4 none 0 (.d32 272),64,.move (.reg 1)⟩ : ScalarStore)
    (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) rfl 1672 (by decide) (by decide) (by decide)
    (fun _ _ sp => scalar_stack_address (frameOffset := 1944) (offset := 272) sp (by decide) (by decide)))
    (by exact ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩)
  apply NestedSlots.cons (NestedSlot.store (⟨0x10ea28,8,.sib 4 none 0 (.d32 264),64,.move (.reg 0)⟩ : ScalarStore)
    (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) rfl 1680 (by decide) (by decide) (by decide)
    (fun _ _ sp => scalar_stack_address (frameOffset := 1944) (offset := 264) sp (by decide) (by decide)))
    (by exact ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩)
  exact .done

private theorem yProductArguments :
    RegisterEffect.Sequence table 3 0x10ea30 (fun _ => False) 0x10ea40 (fun _ => False) := by
  repeat' first
    | exact RegisterEffect.Sequence.stop
    | apply RegisterEffect.Sequence.cons (action := .keep) (after := fun _ => False)
        (by check_register_row) (fun _ h => h)

/-- Pair the four limb copies and the argument setup with the selected field
multiplication, including its first return to the public-point routine. -/
theorem publicYProduct (multiply : PublicMultiplyRows) {w : Wrapper} (image : (operation w).2.image = .p256)
    {args : (operation w).1} {h e ret state initial f g n m start tick s t point}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (outer : Advances (returnBoundary initial) start initial s) (past : start ≤ tick)
    (path : Advances (returnBoundary initial) tick initial t)
    (base : P256At image v tick 0x10e9fc (fun _ => False))
    (pre : CalleePre s (returnBoundary initial) 0x10e6f0 32 65 3352)
    (coordinate : Normalize.Coordinates.XProduct s t (returnBoundary initial) point)
    (inside : ∀ a, (registerRegion s .rdi 65).Contains a ∨ (Stack.region s 3352).Contains a → p256Owned w e a) :
    ∃ count u, Advances (returnBoundary initial) count t u ∧ Normalize.Coordinates s u (returnBoundary initial) point ∧
      P256At image v (tick+count) 0x10ea45 (fun _ => False) := by
  let key := p256Key image
  obtain ⟨copied,_⟩ := NestedSlots.run key v rc ep call machine valid fp src outer past pre.stack
    (pre.avoids _ (by simp)) (fun a hit => inside a (.inr hit))
    (forWrapper image (fun b => NestedSlots b 1944 3352 8 0x10e9fc 0x10ea30) yCoordinateCopy) base
    (fun here => by
      have eq := RunResult.outOfFuel.inj (Option.some.inj (here.rawAdvances.1.symm.trans path))
      rw [eq]
      exact coordinate.rsp)
  have argsReady := RegisterEffect.Sequence.run key v rc ep call machine valid fp src
    (forWrapper image (fun b => RegisterEffect.Sequence b 3 0x10ea30 (fun _ => False) 0x10ea40
      (fun _ => False)) yProductArguments) copied
  apply Normalize.y_product_tracked
    (atStep := fun count _ => P256At image v (tick+count) 0x10ea45 (fun _ => False)) pre coordinate
  intro caller setup callerSP c push calleeSP word rsi rdx rdi _ nested left right
  obtain ⟨count,u,steps,frame,value,paired⟩ := NormalizeFieldSite.run .multiplyY
    (control := fun _ => True) (multiply _ _) image v rc ep call machine valid fp src outer (by omega)
    (path.trans setup) argsReady pre callerSP push nested trivial left right calleeSP word rsi rdx rdi inside
  simp only [Nat.add_assoc] at paired
  exact ⟨count,u,steps,frame,value,paired⟩

end ProvableZdr.Gate.CryptoBridge.P256Body
