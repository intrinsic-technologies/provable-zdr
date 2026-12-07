import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.FieldSelectCopy
import P256.Proofs.Projective.Multiply.Machine.Lookup.Select.Setup
import P256.Proofs.Projective.Multiply.Machine.Lookup.Select.Memory

namespace ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.Program P256.Proofs.Field P256.Proofs.Projective.Multiply.Machine.Lookup.Select
attribute [local instance] bodyBindings

private theorem prepareRegisters : RegisterEffect.Sequence table 3 0x114381 (fun _ => False) 0x11438b (fun _ => False) := by
  apply RegisterEffect.Sequence.cons (target := 0x114385) (after := fun _ => False)
    (action := .write (fun _ => False)) (by check_register_row) (fun _ hf => hf)
  apply RegisterEffect.Sequence.cons (target := 0x114388) (after := fun _ => False)
    (action := .keep) (by check_register_row) (fun _ hf => hf)
  exact .cons (action := .keep) (by check_register_row) (fun _ hf => hf) .stop

private theorem callRegisters : RegisterEffect.Sequence table 3 0x1143ad (fun _ => False) 0x1143ba (fun _ => False) := by
  apply RegisterEffect.Sequence.cons (target := 0x1143b0) (after := fun _ => False)
    (action := .keep) (by check_register_row) (fun _ hf => hf)
  apply RegisterEffect.Sequence.cons (target := 0x1143b5) (after := fun _ => False)
    (action := .keep) (by check_register_row) (fun _ hf => hf)
  exact .cons (action := .keep) (by check_register_row) (fun _ hf => hf) .stop

theorem fieldSelectSetup {w : Wrapper} (image : (operation w).2.image = .p256) {args : (operation w).1}
    {h e ret state initial f g n m tick s take}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (entered : Advances (returnBoundary initial) tick initial s)
    (pre : BinaryFieldPre s (returnBoundary initial) 0x114380 128)
    (choice : (s.regValue .rcx).setWidth 8 = if take then 1 else 0)
    (source : v.Covers (registerRegion s .rsi 32))
    (stack : ∀ a, (Stack.region s 128).Contains a → p256Owned w e a)
    (base : P256At image v tick 0x114380 (fun _ => False)) :
    ∃ t, Advances (returnBoundary initial) 15 s t ∧ CallState s t take ∧
      P256At image v (tick+15) 0x1143ba (fun _ => False) := by
  let key := p256Key image
  obtain ⟨a,four,rdA,loaded,held⟩ := setup_prepare_exact pre.toCalleePre
  obtain ⟨t,eleven,rdT,_,suffix,_⟩ := setup_suffix_exact (returnBoundary initial) pre.outerBoundary a rdA
    (programText_slice (programLoaded_codeIn loaded) 0x1438b setupSuffixBytes (by decide) (by decide +kernel))
    (setup_suffix_pre pre.toCalleePre held)
  have pushed := StackPush.pushWithin key v rc ep call machine valid fp src entered pre.stack
    (fun a ha page => pre.avoids _ (by simp) a ha (.inr page)) stack base (depth := 0)
    (fun here => by cases Option.some.inj (here.rawAdvances.1.symm.trans entered); simp)
    (forWrapper image (fun tbl => StackPush.Registered tbl 0x114380 0x114381 (.reg 3)) (StackPush.register rfl rfl rfl))
    (Nat.le_refl _) (by decide) (by decide)
  have prepared := RegisterEffect.Sequence.run key v rc ep call machine valid fp src
    (forWrapper image (fun tbl => RegisterEffect.Sequence tbl 3 0x114381 (fun _ => False) 0x11438b (fun _ => False))
      prepareRegisters) pushed.1
  have copied := FieldCopy.run image v rc ep call machine valid fp src entered (Nat.le_add_right _ _)
    (s.regValue .rsi) (scratch s) pre.inputBounded pre.inputAllocated source
    (stack_buffer_writable pre.stack (pre.avoids _ (by simp)) (fun _ h => h) (offset := 40)
      (by decide) (by decide) (by decide))
    (fun i hi => stack _ (stack_contains pre (offset := 40) (by decide) (by decide) hi))
    (forWrapper image (fun tbl => FieldCopy tbl 6 4 8 0x11438b 0x1143ad) selectInputCopy) prepared (by
      intro r p k here
      cases Option.some.inj (here.rawAdvances.1.symm.trans (entered.trans four))
      exact ⟨held.agrees.read (r := 6) (n := 64) (by simp [prepareEffect, Effect.components]), held.writes.1⟩)
  have atCall := RegisterEffect.Sequence.run key v rc ep call machine valid fp src
    (forWrapper image (fun tbl => RegisterEffect.Sequence tbl 3 0x1143ad (fun _ => False) 0x1143ba (fun _ => False))
      callRegisters) copied
  exact ⟨t,four.trans eleven,setup_state pre choice rdT (setup_effect_of_parts pre.toCalleePre held suffix),atCall⟩

end ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
