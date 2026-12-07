import ProvableZdr.Gate.CryptoBridge.Walk.NestedStack
import ProvableZdr.Gate.CryptoBridge.Walk.GuardSequence
import ProvableZdr.Gate.CryptoBridge.Walk.P256TableFacts
import ProvableZdr.Gate.CryptoBridge.Walk.ReadBeRegisters
import ProvableZdr.Gate.CryptoBridge.Walk.ReadBeWindows
import P256.Proofs.ReadBe.Entry

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.Program
attribute [local instance] bodyBindings

private abbrev limbCountStore : ScalarStore := ⟨0x1190b4,5,.sib 4 none 0 (.d8 8),64,.move (.reg 1)⟩
private abbrev limbCountLoad : ScalarLoad := ⟨0x1190e9,5,.sib 4 none 0 (.d8 8),64,0⟩
private abbrev dead : StatusFlag → Prop := fun _ => False
private abbrev allFlags : StatusFlag → Prop := fun _ => True

/-- From the six saved registers, follow the measured capacity and count
checks to the first limb. All stack access is relative to this ReadBe entry. -/
theorem readBeFront {w : Wrapper} (image : (operation w).2.image = .p256)
    {args : (operation w).1} {h e ret state initial f g n m tick s input}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (path : Advances (returnBoundary initial) tick initial s) (pre : P256.Proofs.ReadBe.Pre s (returnBoundary initial))
    (bytes : (registerRegion s .rdi 32).HasBytes s.external input) :
    let key : (operation w).2.image ≠ .aesGcm := fun eq => by simp [image] at eq
    let inside := w.writeFootprint ((operation w).2.image.output e.after) (stackPtr e.after).toNat (stackPtr e.after).toNat
    let atPC := RegisterEffect.AtPC (keyBodyTable w key) inside (returnBoundary initial) v.watch initial (runnerRAM v) e.after
    atPC (tick+6) 0x11909a GuardOp.live → (∀ a, (Stack.region s 128).Contains a → inside a) →
    ∃ t, Advances (returnBoundary initial) 38 s t ∧ P256.Proofs.ReadBe.LoopState s t input 0 ∧
      atPC (tick+38) 0x11914e GuardOp.live := by
  intro key inside atPC p6 contain
  have p12 : atPC (tick+12) 0x1190ab GuardOp.live :=
    RegisterEffect.Sequence.run (tick := tick+6) key v rc ep call machine valid fp src
      (forWrapper image (fun body => RegisterEffect.Sequence body 6 _ _ _ _) readBeCapacityRows) p6
  obtain ⟨a,toA,pc,_,_,_,_⟩ := readBeCapacityCheckpoint pre
  have p13 : atPC (tick+13) 0x1190b1 GuardOp.live := p12.guardTo key v rc ep call machine valid fp src
    (forWrapper image (fun body => GuardOp.Registered body _ (.branch (.conditional 2) 6 0xe5)) (GuardOp.register rfl ⟨by decide,by decide⟩ rfl rfl)) ⟨a,path.trans toA,pc⟩
  have p14 : atPC (tick+14) 0x1190b4 GuardOp.live := p13.step key v rc ep call machine valid fp src
    (forWrapper image (fun body => RegisterEffect.Registered body _ _ .keep) (by check_register_row)) (fun _ h => h)
  have p15 : atPC (tick+15) 0x1190b9 GuardOp.live := by
    apply RegisterEffect.AtPC.storeCalleeSlot key v rc ep call machine valid fp src path (by omega) pre.stack contain
      limbCountStore (forWrapper image (fun body => limbCountStore.Registered body)
        (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl)) rfl p14 (offset := 64) _ (pre.avoids _ (by simp))
      (by decide) (by decide) (by decide)
    intro r p k here
    obtain ⟨a,marked,sp⟩ := readBeStoreCheckpoint pre
    have eq : r = a := RunResult.outOfFuel.inj (Option.some.inj (here.rawAdvances.1.symm.trans (path.trans marked)))
    rw [eq]
    change stackPtr a + 8 = _
    rw [sp,P256.Proofs.ReadBe.frameBase]
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    rfl
  have p23 : atPC (tick+23) 0x1190d4 GuardOp.live :=
    RegisterEffect.Sequence.run (tick := tick+15) key v rc ep call machine valid fp src
      (forWrapper image (fun body => RegisterEffect.Sequence body 8 _ _ _ _) readBeSizeRows) p15
  obtain ⟨t,marks,steps,raw⟩ := P256.Proofs.ReadBe.entry_with_checkpoints pre bytes
  have p24 : atPC (tick+24) 0x1190d8 GuardOp.live := p23.guard key v rc ep call machine valid fp src
    (forWrapper image (fun body => GuardOp.Registered body _ (.cmov64 2 13 6)) (GuardOp.register rfl (by unfold GuardOp.CheckedOperands; decide) rfl rfl)) (fun _ => rfl)
  have p25 : atPC (tick+25) 0x1190db GuardOp.live := p24.guard key v rc ep call machine valid fp src
    (forWrapper image (fun body => GuardOp.Registered body _ (.test64 13 13)) (GuardOp.register rfl trivial rfl rfl)) (fun _ => rfl)
  have p26 : atPC (tick+26) 0x1190e1 GuardOp.live := by
    obtain ⟨q,run,ip⟩ := marks.clamp
    exact p25.guardTo key v rc ep call machine valid fp src
      (forWrapper image (fun body => GuardOp.Registered body _ (.branch (.conditional 4) 6 0x8f)) (GuardOp.register rfl ⟨by decide,by decide⟩ rfl rfl)) ⟨q,path.trans run,ip⟩
  have p27 : atPC (tick+27) 0x1190e5 GuardOp.live := p26.step key v rc ep call machine valid fp src
    (forWrapper image (fun body => RegisterEffect.Registered body _ _ .keep) (by check_register_row)) (fun _ h => h)
  have p28 : atPC (tick+28) 0x1190e9 dead := p27.step key v rc ep call machine valid fp src
    (forWrapper image (fun body => RegisterEffect.Registered body _ _ (.write dead)) (by check_register_row)) (fun _ h => h)
  have p29 : atPC (tick+29) 0x1190ee dead := by
    apply RegisterEffect.AtPC.loadCalleeSlot key v rc ep call machine valid fp src path (by omega) pre.stack contain
      limbCountLoad (forWrapper image (fun body => limbCountLoad.Registered body)
        (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl)) p28 (offset := 64) _ (by decide) (by decide)
    intro r p k here
    obtain ⟨q,run,_,sp⟩ := marks.countLoad
    have eq : r = q := RunResult.outOfFuel.inj (Option.some.inj (here.rawAdvances.1.symm.trans (path.trans run)))
    rw [eq]
    change stackPtr q + 8 = _
    rw [sp,P256.Proofs.ReadBe.frameBase]
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    rfl
  have p30 : atPC (tick+30) 0x1190f1 GuardOp.live := p29.step key v rc ep call machine valid fp src
    (forWrapper image (fun body => RegisterEffect.Registered body _ _ (.write allFlags)) (by check_register_row)) (fun _ _ => trivial)
  have p31 : atPC (tick+31) 0x1190f5 GuardOp.live := p30.guard key v rc ep call machine valid fp src
    (forWrapper image (fun body => GuardOp.Registered body _ (.cmov64 2 5 0)) (GuardOp.register rfl (by unfold GuardOp.CheckedOperands; decide) rfl rfl)) (fun _ => rfl)
  have p32 : atPC (tick+32) 0x1190f8 GuardOp.live := p31.guard key v rc ep call machine valid fp src
    (forWrapper image (fun body => GuardOp.Registered body _ (.test64 5 5)) (GuardOp.register rfl trivial rfl rfl)) (fun _ => rfl)
  have p33 : atPC (tick+33) 0x1190fa GuardOp.live := by
    obtain ⟨q,run,ip⟩ := marks.count
    exact p32.guardTo key v rc ep call machine valid fp src
      (forWrapper image (fun body => GuardOp.Registered body _ (.branch (.conditional 4) 2 0x76)) (GuardOp.register rfl ⟨by decide,by decide⟩ rfl rfl)) ⟨q,path.trans run,ip⟩
  have p34 : atPC (tick+34) 0x1190fd GuardOp.live := p33.step key v rc ep call machine valid fp src
    (forWrapper image (fun body => RegisterEffect.Registered body _ _ .keep) (by check_register_row)) (fun _ h => h)
  have p35 : atPC (tick+35) 0x119100 GuardOp.live := p34.step key v rc ep call machine valid fp src
    (forWrapper image (fun body => RegisterEffect.Registered body _ _ (.write allFlags)) (by check_register_row)) (fun _ _ => trivial)
  have p36 : atPC (tick+36) 0x119104 dead := p35.step key v rc ep call machine valid fp src
    (forWrapper image (fun body => RegisterEffect.Registered body _ _ (.write dead)) (by check_register_row)) (fun _ h => h)
  have p37 : atPC (tick+37) 0x119107 GuardOp.live := p36.step key v rc ep call machine valid fp src
    (forWrapper image (fun body => RegisterEffect.Registered body _ _ (.write GuardOp.live)) (by check_register_row)) (fun _ h => h)
  have p38 : atPC (tick+38) 0x11914e GuardOp.live := p37.guard key v rc ep call machine valid fp src
    (forWrapper image (fun body => GuardOp.Registered body _ (.branch .jump 2 0x45)) (GuardOp.register rfl ⟨by decide,by decide⟩ rfl rfl)) (fun _ => rfl)
  exact ⟨t,steps,raw,p38⟩

end ProvableZdr.Gate.CryptoBridge.P256Body
