import ProvableZdr.Gate.CryptoBridge.Walk.P256ScalarStores.Page002
import ProvableZdr.Gate.CryptoBridge.Walk.PublicCopy
import ProvableZdr.Gate.CryptoBridge.Walk.StackOffsetStore
import P256.Proofs.PublicKeyWrapper.Compute.Tag.Entry

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.Program P256.Proofs.PublicKeyWrapper
attribute [local instance] bodyBindings

/-- Initialize the scalar decoder's bit count and four result limbs, then
pass both stack buffers to the measured interior CALL. -/
theorem publicDecoderSetup {h e ret state initial input f g n m}
    (v : EntryView e.after initial) (rc : Reached installed h e.before)
    (ep : Endpoint installed h e.before state) (call : CryptoCall .p256 e ret)
    (entry : e.after.RIP.toNat = publicOp.entry) (machine : MachineReady initial)
    (valid : publicOp.valid initial input) (obs : publicOp.observed e.after input) (fp : Footprint v .p256)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after) :
    ∃ t, Advances (returnBoundary initial) 47 initial t ∧ Compute.Tag.ReadEntry initial t input ∧
      PublicAt v 47 0x101e27 := by
  have key : (operation .publicKey).2.image ≠ .aesGcm := by decide
  obtain ⟨s,path,decoded,base⟩ := publicCopied v rc ep call entry machine valid obs fp src
  have raw := valid.choose_spec
  have stack := stackOfValid .publicKey valid
  have pages : (Prelude.Stack.region initial Wrapper.publicKey.stackBudget).Avoids P256.Spec.Program.Routines.InPageTables :=
    fun a mem page => call_stack_avoids raw a mem (.inr page)
  obtain ⟨t,ten,post⟩ := Compute.Tag.decoder_entry_exact raw decoded (outer_boundary raw machine.2 machine.1)
  have atCopy : StackPush.Located table _ _ _ _ _ _ 37 GuardOp.live 0x101dcf 344 :=
    ⟨base.paired,fun here => by
      cases Option.some.inj (here.rawAdvances.1.symm.trans path)
      exact ⟨decoded.rip,decoded.rsp⟩⟩
  let bitsSlot : ScalarStore := ⟨0x101dcf,8,.sib 4 none 0 (.d8 68),32,.move (.imm 256)⟩
  have bits : PublicAt v 38 0x101dd7 := by
    refine RegisterEffect.AtPC.stackMoveWritable key v rc ep call machine valid fp src bitsSlot base
      (registeredScalarStores002 (List.getElem_mem (l := scalarStores002) (n := 8) (by decide))) rfl (offset := 276) ?_ ?_ (by decide) (by decide)
    · intro r p k here
      change stackPtr r + 68 = _
      rw [(atCopy.position here).2]
      simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
      rfl
    · apply stack_sub_writable stack pages (by decide) (by decide) (by decide)
      rw [stack_sub_toNat stack (by decide : 276 ≤ Wrapper.publicKey.stackBudget)]
      have align : (stackPtr initial).toNat % 16 = 8 := stack.2.2.2
      have low := (stack_bounds stack).1
      change 3832 ≤ _ at low
      have hmod := Nat.mod_mod_of_dvd ((stackPtr initial).toNat-276) (show 4 ∣ 4096 by decide)
      simp only [bitsSlot,Nat.reduceDiv]
      omega
  have atZero := bits.withStack src atCopy ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
  have z1 := RegisterEffect.AtPC.stackMoveAtDepth key v rc ep call machine valid fp src
    ⟨0x101dd7,12,.sib 4 none 0 (.d32 192),64,.move (.imm 0)⟩
    (registeredScalarStores002 (List.getElem_mem (l := scalarStores002) (n := 9) (by decide))) atZero
    (displacement := 192) (offset := 152) (fun _ => rfl) rfl rfl rfl
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ pages (by decide) (by decide)
  have z2 := RegisterEffect.AtPC.stackMoveAtDepth key v rc ep call machine valid fp src
    ⟨0x101de3,12,.sib 4 none 0 (.d32 184),64,.move (.imm 0)⟩
    (registeredScalarStores002 (List.getElem_mem (l := scalarStores002) (n := 10) (by decide))) z1
    (displacement := 184) (offset := 160) (fun _ => rfl) rfl rfl rfl
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ pages (by decide) (by decide)
  have z3 := RegisterEffect.AtPC.stackMoveAtDepth key v rc ep call machine valid fp src
    ⟨0x101def,12,.sib 4 none 0 (.d32 176),64,.move (.imm 0)⟩
    (registeredScalarStores002 (List.getElem_mem (l := scalarStores002) (n := 11) (by decide))) z2
    (displacement := 176) (offset := 168) (fun _ => rfl) rfl rfl rfl
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ pages (by decide) (by decide)
  have z4 := RegisterEffect.AtPC.stackMoveAtDepth key v rc ep call machine valid fp src
    ⟨0x101dfb,12,.sib 4 none 0 (.d32 168),64,.move (.imm 0)⟩
    (registeredScalarStores002 (List.getElem_mem (l := scalarStores002) (n := 12) (by decide))) z3
    (displacement := 168) (offset := 176) (fun _ => rfl) rfl rfl rfl
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ pages (by decide) (by decide)
  have args : PublicAt v 42 0x101e07 := ⟨z4.paired,fun here => (z4.position here).1⟩
  have passArgs : RegisterEffect.Sequence table 5 0x101e07 GuardOp.live 0x101e27 GuardOp.live := by
    apply RegisterEffect.Sequence.cons (target := 0x101e0f) (after := GuardOp.live) (action := .keep)
      (by check_register_row) (fun _ h => h)
    apply RegisterEffect.Sequence.cons (target := 0x101e17) (after := GuardOp.live) (action := .keep)
      (by check_register_row) (fun _ h => h)
    apply RegisterEffect.Sequence.cons (target := 0x101e1c) (after := GuardOp.live) (action := .keep)
      (by check_register_row) (fun _ h => h)
    apply RegisterEffect.Sequence.cons (target := 0x101e21) (after := GuardOp.live) (action := .keep)
      (by check_register_row) (fun _ h => h)
    apply RegisterEffect.Sequence.cons (target := 0x101e27) (after := GuardOp.live) (action := .keep)
      (by check_register_row) (fun _ h => h)
    exact .stop
  exact ⟨t,path.trans ten,post,passArgs.run key v rc ep call machine valid fp src args⟩

end ProvableZdr.Gate.CryptoBridge.P256Body
