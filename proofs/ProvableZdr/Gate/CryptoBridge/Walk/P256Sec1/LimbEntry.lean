import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.CanonicalSlot
import ProvableZdr.Gate.CryptoBridge.Walk.P256TableFacts
import ProvableZdr.Gate.CryptoBridge.Walk.GuardSequence
import P256.Proofs.Sec1.Affine.Uncompressed.Parse.Selector.Entry

namespace ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open Prelude P256.Proofs.Program P256.Proofs.Program.LimbSelect
open P256.Proofs.Sec1.Affine.Uncompressed.Parse
attribute [local instance] bodyBindings

private abbrev saveChoice : ScalarStore := ⟨0x1191c4,5,.sib 4 none 0 (.d8 7),8,.move (.reg 8)⟩
private abbrev loadChoice : ScalarLoad := ⟨0x1191ce,5,.sib 4 none 0 (.d8 7),8,0⟩
private abbrev saveLeft : ScalarStore := ⟨0x1191d3,5,.sib 4 none 0 (.d8 8),64,.move (.reg 6)⟩
private abbrev saveRight : ScalarStore := ⟨0x1191d8,5,.sib 4 none 0 (.d8 16),64,.move (.reg 1)⟩

/-- The four-limb path saves the choice and both lengths, tests that the
lengths agree and enters the loop with index zero. -/
theorem limbEntry {h e ret state initial f g n m j s select live} {w : Wrapper} {args : (operation w).1}
    (image : (operation w).2.image = .p256) (key : (operation w).2.image ≠ .aesGcm)
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (path : Advances (returnBoundary initial) j initial s) (base : BodyAt w key v j 0x1191c0 live)
    (pre : LimbSelect.Pre s (returnBoundary initial)) (choice : (s.regValue .r8).setWidth 8 = if select then 1 else 0)
    (inside : ∀ a, (Stack.region s 80).Contains a → outerFrame w e a) :
    ∃ t, Advances (returnBoundary initial) 12 s t ∧ LoopState s t select 0 ∧ t.RIP = 0x1191f0 ∧
      BodyAt w key v (j+12) 0x1191f0 GuardOp.live := by
  obtain ⟨⟨a,eight,ip8⟩,⟨b,ten,ip10⟩,t,twelve,loop,ip⟩ := Selector.enter pre choice
  obtain ⟨z,one,_,held⟩ :=
    (sub_r64_imm8_effect_step 0x1191c0 0x48 0xec 72 (by simp [RexWPrefix]) (by decide) (by decide)).advances
      (readyToStep pre.machine pre.bindingsSupported)
      (programText_slice (programLoaded_codeIn pre.loaded) 0x191c0 _ (by decide) rfl) pre.rip
      (boundary_ne_program pre.outerBoundary (inProgram_of_textOffset 0x191c4 (by decide)))
  have first : BodyAt w key v (j+1) 0x1191c4 GuardOp.live := base.step key v rc ep call machine valid fp src
    (action := .write (fun _ => True)) (forWrapper image (fun tbl => RegisterEffect.Registered tbl _ _ _) (by check_register_row))
    (fun _ _ => trivial)
  let atDepth tick pc := StackAt (w := w) (key := key) v s tick pc GuardOp.live 72
  have p1 : atDepth (j+1) 0x1191c4 := ⟨first,fun here => by
    cases Option.some.inj (here.rawAdvances.1.symm.trans (path.trans one))
    exact held.writes⟩
  have keep {tick pc target} (loc : atDepth tick pc) (next : BodyAt w key v (tick+1) target GuardOp.live)
      (row : RegisterEffect.PreservesStack table pc) : atDepth (tick+1) target :=
    ⟨next,RegisterEffect.AtPC.keepRegister (reg := 4) src loc.atPC next loc.position
      (forWrapper image (fun tbl => RegisterEffect.PreservesStack tbl pc) row)⟩
  have store {tick} (x : ScalarStore) {value : StoreSource x.bits} (off : Nat) (loc : atDepth tick x.pc)
      (earlier : j ≤ tick) (row : x.Registered table) (mov : x.op = .move value)
      (addr : ∀ r : RamState, stackPtr r = stackPtr s-72 → x.addr r = stackPtr s - BitVec.ofNat 64 off)
      (fit : off ≤ 80) (extent : x.bits/8 ≤ off+8) (pos : 0 < x.bits/8)
      (pres : RegisterEffect.PreservesStack table x.pc) : atDepth (tick+1) (x.pc+BitVec.ofNat 64 x.length) :=
    keep loc (RegisterEffect.AtPC.storeCalleeSlot key v rc ep call machine valid fp src path earlier pre.stack inside x
      (forWrapper image (fun tbl => x.Registered tbl) row) mov loc.atPC (offset := off) (fun here => addr _ (loc.position here))
      (pre.avoids _ (by simp)) fit extent pos) pres
  have p2 := store saveChoice 65 p1 (by omega) (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl rfl) rfl
    (fun _ sp => LimbSelect.stack_offset sp (offset := 7) (by decide) _) (by decide) (by decide) (by decide)
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
  have p3 : atDepth (j+3) 0x1191ce := keep p2 (p2.atPC.step key v rc ep call machine valid fp src (action := .keep)
    (forWrapper image (fun tbl => RegisterEffect.Registered tbl _ _ _) (by check_register_row)) (fun _ h => h))
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
  have p4 : atDepth (j+4) 0x1191d3 := keep p3 (RegisterEffect.AtPC.loadCalleeSlot key v rc ep call machine valid fp src
    path (by omega) pre.stack inside loadChoice
    (forWrapper image (fun tbl => loadChoice.Registered tbl) (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl))
    p3.atPC (offset := 65) (fun here => LimbSelect.stack_offset (p3.position here) (offset := 7) (by decide) _)
    (by decide) (by decide)) ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
  have p5 := store saveLeft 64 p4 (by omega) (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl rfl) rfl
    (fun _ sp => LimbSelect.stack_offset sp (offset := 8) (by decide) _) (by decide) (by decide) (by decide)
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
  have p6 := store saveRight 56 p5 (by omega) (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl rfl) rfl
    (fun _ sp => LimbSelect.stack_offset sp (offset := 16) (by decide) _) (by decide) (by decide) (by decide)
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
  have p7 : BodyAt w key v (j+7) 0x1191e0 GuardOp.live := p6.atPC.step key v rc ep call machine valid fp src
    (action := .write (fun _ => True)) (forWrapper image (fun tbl => RegisterEffect.Registered tbl _ _ _) (by check_register_row))
    (fun _ _ => trivial)
  have p8 := p7.guardTo key v rc ep call machine valid fp src (op := .branch (.conditional 5) 2 0x2d)
    (forWrapper image (fun tbl => GuardOp.Registered tbl _ _) (GuardOp.register rfl ⟨by decide,by decide⟩ rfl rfl))
    ⟨a,path.trans eight,ip8⟩
  have p9 := p8.guard key v rc ep call machine valid fp src (op := .test64 6 6)
    (forWrapper image (fun tbl => GuardOp.Registered tbl _ _) (GuardOp.register rfl trivial rfl rfl)) (fun _ => rfl)
  have p10 := p9.guardTo key v rc ep call machine valid fp src (op := .branch (.conditional 4) 2 0x23)
    (forWrapper image (fun tbl => GuardOp.Registered tbl _ _) (GuardOp.register rfl ⟨by decide,by decide⟩ rfl rfl))
    ⟨b,path.trans ten,ip10⟩
  have p11 : BodyAt w key v (j+11) 0x1191e9 GuardOp.live := p10.step key v rc ep call machine valid fp src
    (action := .write GuardOp.live) (forWrapper image (fun tbl => RegisterEffect.Registered tbl _ _ _) (by check_register_row))
    (fun _ h => h)
  exact ⟨t,twelve,loop,ip,p11.step key v rc ep call machine valid fp src (action := .keep)
    (forWrapper image (fun tbl => RegisterEffect.Registered tbl _ _ _) (by check_register_row)) (fun _ h => h)⟩

end ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
