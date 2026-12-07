import ProvableZdr.Gate.CryptoBridge.Walk.ReadBeLimb
import ProvableZdr.Gate.CryptoBridge.Walk.NestedStack
import ProvableZdr.Gate.CryptoBridge.Walk.P256At

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.Program
attribute [local instance] bodyBindings

private abbrev scratchClear : ScalarStore := ⟨0x119161,9,.sib 4 none 0 (.d8 16),64,.move (.imm 0)⟩
private abbrev allFlags : StatusFlag → Prop := fun _ => True

/-- Pair the sixteen instructions from the limb head to the called memcpy.
Both the scratch store and the measured indirect CALL use the decoder's local stack. -/
theorem readBeLimbCall {w : Wrapper} (image : (operation w).2.image = .p256) {args : (operation w).1}
    {h e ret state initial f g n m before b tick t limb}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (entry : Advances (returnBoundary initial) before initial b) (past : before ≤ tick)
    (pre : P256.Proofs.ReadBe.Pre b (returnBoundary initial))
    (contained : ∀ a, (Stack.region b 128).Contains a → p256Owned w e a)
    (start : P256At image v tick 0x11914e) (path : Advances (returnBoundary initial) tick initial t)
    (marks : P256.Proofs.ReadBe.LimbCopyPath b t (returnBoundary initial) limb) :
    P256At image v (tick+16) 0x11c930 := by
  let key := p256Key image
  have cmp : P256At image v (tick+1) 0x119152 := start.step key v rc ep call machine valid fp src
    (forWrapper image (fun body => RegisterEffect.Registered body _ _ (.write allFlags)) (by check_register_row)) (fun _ _ => trivial)
  have mov : P256At image v (tick+2) 0x119157 := cmp.step key v rc ep call machine valid fp src
    (forWrapper image (fun body => RegisterEffect.Registered body _ _ .keep) (by check_register_row)) (fun _ h => h)
  have cmov : P256At image v (tick+3) 0x11915b := mov.guard key v rc ep call machine valid fp src
    (forWrapper image (fun body => GuardOp.Registered body _ (.cmov64 2 0 13))
      (GuardOp.register rfl (by unfold GuardOp.CheckedOperands; decide) rfl rfl)) (fun _ => rfl)
  have size : P256At image v (tick+4) 0x11915e := cmov.step key v rc ep call machine valid fp src
    (forWrapper image (fun body => RegisterEffect.Registered body _ _ .keep) (by check_register_row)) (fun _ h => h)
  have neg : P256At image v (tick+5) 0x119161 := size.step key v rc ep call machine valid fp src
    (forWrapper image (fun body => RegisterEffect.Registered body _ _ (.write allFlags)) (by check_register_row)) (fun _ _ => trivial)
  have cleared : P256At image v (tick+6) 0x11916a := by
    apply RegisterEffect.AtPC.storeCalleeSlot key v rc ep call machine valid fp src entry (by omega) pre.stack contained
      scratchClear (forWrapper image (fun body => scratchClear.Registered body)
        (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl)) rfl neg (offset := 56) _
      (pre.avoids _ (by simp)) (by decide) (by decide) (by decide)
    intro r p k here
    obtain ⟨q,five,_,sp⟩ := marks.clear
    have eq := RunResult.outOfFuel.inj (Option.some.inj (here.rawAdvances.1.symm.trans (path.trans five)))
    change stackPtr r + 16 = _
    rw [eq, sp, P256.Proofs.ReadBe.frameBase_add16]
    rfl
  have branch : P256At image v (tick+7) 0x119110 := by
    obtain ⟨q,seven,ip⟩ := marks.arguments
    exact cleared.guardTo key v rc ep call machine valid fp src
      (forWrapper image (fun body => GuardOp.Registered body _ (.branch (.conditional 5) 2 ((0xa4 : BitVec 8).signExtend 64)))
        (GuardOp.register rfl ⟨by decide,by decide⟩ rfl rfl)) ⟨q,path.trans seven,ip⟩
  have arguments : P256At image v (tick+15) 0x11912b :=
    RegisterEffect.Sequence.run (tick := tick+7) key v rc ep call machine valid fp src
      (forWrapper image (fun body => RegisterEffect.Sequence body 8 _ _ _ _) readBeArgumentRows) branch
  apply arguments.advance src
  intro r p k here i
  obtain ⟨raw,fifteen,setup⟩ := marks.caller
  have eq := RunResult.outOfFuel.inj (Option.some.inj (here.rawAdvances.1.symm.trans (path.trans fifteen)))
  subst raw
  have addr := setup.frame.push_address
  have write := writable_of_grow (stack_sub_writable8 pre.stack pre.stack_avoids_tables (offset := 80)
    (by decide) (by decide)) (here.backedSince entry (by omega))
  have data : DataWritable r (pushAddr r) 8 := addr ▸ ⟨write.low,write.mem,write.tables⟩
  obtain ⟨row,word,_⟩ := IndirectCall.p256_checked (s := ⟨0x11912b,0xeb3c7,0x11c930⟩) (by decide)
  obtain ⟨_,_,_,_,cur⟩ := here.cursor src
  obtain ⟨z,q,u,owned,ready,ip,_⟩ := IndirectCall.reached key v rc ep call machine valid fp src here
    (forWrapper image (fun body => IndirectCall.Registered body 0x11912b 0xeb3c7) row)
    (cur.fullCPU.rip.symm.trans (arguments.rip here)) (by simpa only [image] using word) (arguments.paired.2 here) data (fun _ hit => by
      obtain ⟨j,short,rfl⟩ := hit
      rw [addr]
      apply contained
      exact stack_buffer_contains pre.stack (offset := 80) (len := 8) (by decide) (by decide)
        (memoryRegion_contains_add (stack_buffer_bounded pre.stack (offset := 80) (len := 8) (by decide) (by decide))
          (Nat.le_refl _) (Nat.le_refl _) short)) i
  exact ⟨z,q,u,owned,ready,ip⟩

end ProvableZdr.Gate.CryptoBridge.P256Body
