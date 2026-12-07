import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.SerializerStackRows
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.AffineChoice
import ProvableZdr.Gate.CryptoBridge.Walk.NestedOperand
import P256.Proofs.Sec1Serialize.Tail.Initialize

namespace ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open Prelude P256.Proofs.Program P256.Proofs.Sec1Serialize
attribute [local instance] bodyBindings

private abbrev savedInputWord : ScalarLoad := ⟨0x111134,5,.sib 4 none 0 (.d8 120),64,0⟩
private abbrev infinityWord : ScalarLoad := ⟨0x111139,3,.base 0 (.d8 64),32,7⟩

/-- Clear the two scratch buffers, recover the input's infinity bit through
the validity helper, and initialize the byte-selection loop. -/
theorem serializerInitialize {h e ret state initial f g n m first j s t bytes infinity live}
    {w : Wrapper} {args : (operation w).1} (image : (operation w).2.image = .p256)
    (key : (operation w).2.image ≠ .aesGcm) (v : EntryView e.after initial)
    (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (entered : Advances (returnBoundary initial) first initial s) (past : first ≤ j)
    (toT : Advances (returnBoundary initial) j initial t) (pre : CalleePre s (returnBoundary initial) 0x110d70 72 65 328)
    (read : v.Covers (registerRegion s .rsi 72)) (inside : ∀ a, (Stack.region s 328).Contains a → outerFrame w e a)
    (entry : EncodedEntry s t (returnBoundary initial) bytes infinity) (base : BodyAt w key v j 0x1110cc live) :
    ∃ u, Advances (returnBoundary initial) 29 t u ∧ SelectionEntry s u (returnBoundary initial) bytes infinity ∧
      BodyAt w key v (j+29) 0x1111a0 (fun _ => False) := by
  have start : StackAt (w := w) (key := key) v s j 0x1110cc live 312 :=
    ⟨base,fun here => by cases Option.some.inj (here.rawAdvances.1.symm.trans toT); exact entry.state.rsp⟩
  have nineAt := StackBlock.runWithin key v rc ep call machine valid fp src entered pre.stack inside (pre.avoids _ (by simp))
    (by decide) (by decide) (forWrapper image (fun tbl => StackBlock tbl 312 328 9 0x1110cc 0x111134) firstZeroRows) past start
  obtain ⟨a,nine,zero,ipA⟩ := prepare_zero_first_exact pre entry
  obtain ⟨⟨b,c,one,ptr,two,stC,ipC⟩,d,eight,choice,ipD,flag⟩ := prepare_choose_exact pre zero ipA
  have toB := (toT.trans nine).trans one
  have atB := RegisterEffect.AtPC.loadCalleeSlot key v rc ep call machine valid fp src entered (by omega) pre.stack inside
    savedInputWord (forWrapper image (fun tbl => savedInputWord.Registered tbl) (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl))
    nineAt.atPC (offset := 192) (fun here => ScalarFrame.scalar_stack_address (offset := 120)
      (nineAt.position here) (by decide) (by decide)) (by decide) (by decide)
  have atC : BodyAt w key v (j+11) 0x11113c (fun _ => False) := by
    apply RegisterEffect.AtPC.loadReachedOperand key v rc ep call machine valid fp src infinityWord
      (forWrapper image (fun tbl => infinityWord.Registered tbl) (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl)) atB
    intro r p k here
    cases Option.some.inj (here.rawAdvances.1.symm.trans toB)
    change MemReadable b (b.regValue .rax+64) 4 ∧ ∀ i < 4, v.watch (b.regValue .rax+64+BitVec.ofNat 64 i)
    rw [ptr]
    exact here.regionOperand entered (by omega) pre.inputBounded pre.inputAllocated read (by decide : 64+4 ≤ 72)
  have atD := choiceWithin image key v rc ep call machine valid fp src entered (by omega) (toB.trans two)
    pre inside stC.state (by decide) (by decide) (by decide) 0x1113c 0x7f2f 0x111141 (by decide) (by decide +kernel)
    (by decide) ipC rfl (StackPush.register rfl rfl rfl) atC
  have toD := (toT.trans nine).trans eight
  have loc : StackAt (w := w) (key := key) v s (j+17) 0x111141 (fun _ => False) 312 :=
    ⟨atD,fun here => by cases Option.some.inj (here.rawAdvances.1.symm.trans toD); exact choice.state.rsp⟩
  have atU := StackBlock.runWithin key v rc ep call machine valid fp src entered pre.stack inside (pre.avoids _ (by simp))
    (by decide) (by decide) (forWrapper image (fun tbl => StackBlock tbl 312 328 12 0x111141 0x1111a0) secondZeroRows) (by omega) loc
  obtain ⟨u,twelve,initialized⟩ := prepare_zero_second_index_exact pre choice ipD flag
  exact ⟨u,(nine.trans eight).trans twelve,initialized,atU.atPC⟩

end ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
