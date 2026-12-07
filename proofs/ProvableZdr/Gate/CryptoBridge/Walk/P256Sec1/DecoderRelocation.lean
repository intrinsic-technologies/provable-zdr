import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.StackMove
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.Guards
import ProvableZdr.Gate.CryptoBridge.Walk.StackLoad

set_option maxRecDepth 16384

namespace ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open Prelude P256.Proofs.Program P256.Proofs.Sec1.Wrapper
attribute [local instance] bodyBindings

private abbrev Located {e : Edge} {s} (v : EntryView e.after s) (tick : Nat) (pc : BitVec 64) :=
  StackPush.Located table (inside e) (returnBoundary s) v.watch s (runnerRAM v) e.after tick GuardOp.live pc 552

set_option maxHeartbeats 1200000 in
/-- The decoder relocates its 65-byte input using overlapping dword and
qword stack slots before passing the resulting encoding to the affine routine. -/
theorem decoderRelocation {h e ret state initial input f g n m tick}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall .p256 e ret) (machine : MachineReady initial) (valid : sec1Op.valid initial input)
    (fp : Footprint v .p256) (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (base : Located v tick 0x10e561) : Sec1At v (tick+36) 0x10e62d := by
  have key : (operation .sec1).2.image ≠ .aesGcm := by decide
  have rd {j} (disp : Nat) (x : ScalarLoad) (loc : Located v j x.pc) (row : x.Registered table)
      (address : ∀ r : RamState, x.addr r = stackPtr r + BitVec.ofNat 64 disp) (off : 552 = (552-disp)+disp)
      (dst : x.dst ≠ 4) (top : x.bits/8 ≤ (552-disp)+8) :
      Located v (j+1) (x.pc+BitVec.ofNat 64 x.length) :=
    RegisterEffect.AtPC.stackLoadAtDepth key v rc ep call machine valid fp src x row loc address off dst
      (Nat.le_trans (Nat.sub_le _ _) (by decide : 552 ≤ Wrapper.sec1.stackBudget)) top
  have wr {j} (disp : Nat) (x : ScalarStore) {value : StoreSource x.bits} (loc : Located v j x.pc)
      (row : x.Registered table) (move : x.op = .move value)
      (address : ∀ r : RamState, x.addr r = stackPtr r + BitVec.ofNat 64 disp) (off : 552 = (552-disp)+disp)
      (keep : RegisterEffect.PreservesStack table x.pc) (top : x.bits/8 ≤ (552-disp)) (pos : 0 < x.bits/8) :
      Located v (j+1) (x.pc+BitVec.ofNat 64 x.length) :=
    moveAtDepth key v rc ep call machine valid fp src x row move loc address off keep
      (call_stack_avoids valid.choose_spec) (Nat.le_trans (Nat.sub_le _ _) (by decide : 552 ≤ Wrapper.sec1.stackBudget)) top pos
  have p1 := rd 0 ⟨0x10e561,3,.sib 4 none 0 .none,32,0⟩ base
    (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) (fun _ => rfl) rfl (by decide) (by decide)
  have p2 := rd 3 ⟨0x10e564,4,.sib 4 none 0 (.d8 3),32,1⟩ p1
    (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) (fun _ => rfl) rfl (by decide) (by decide)
  have p3 := wr 156 ⟨0x10e568,7,.sib 4 none 0 (.d32 156),32,.move (.reg 0)⟩ p2
    (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl rfl) rfl (fun _ => rfl) rfl
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ (by decide) (by decide)
  have p4 := wr 159 ⟨0x10e56f,7,.sib 4 none 0 (.d32 159),32,.move (.reg 1)⟩ p3
    (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl rfl) rfl (fun _ => rfl) rfl
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ (by decide) (by decide)
  have p5 := rd 7 ⟨0x10e576,4,.sib 4 none 0 (.d8 7),32,0⟩ p4
    (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) (fun _ => rfl) rfl (by decide) (by decide)
  have p6 := rd 11 ⟨0x10e57a,5,.sib 4 none 0 (.d8 11),64,1⟩ p5
    (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) (fun _ => rfl) rfl (by decide) (by decide)
  have p7 := wr 80 ⟨0x10e57f,5,.sib 4 none 0 (.d8 80),64,.move (.reg 1)⟩ p6
    (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl rfl) rfl (fun _ => rfl) rfl
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ (by decide) (by decide)
  have p8 := rd 19 ⟨0x10e584,5,.sib 4 none 0 (.d8 19),64,1⟩ p7
    (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) (fun _ => rfl) rfl (by decide) (by decide)
  have p9 := wr 88 ⟨0x10e589,5,.sib 4 none 0 (.d8 88),64,.move (.reg 1)⟩ p8
    (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl rfl) rfl (fun _ => rfl) rfl
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ (by decide) (by decide)
  have p10 := rd 27 ⟨0x10e58e,5,.sib 4 none 0 (.d8 27),64,1⟩ p9
    (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) (fun _ => rfl) rfl (by decide) (by decide)
  have p11 := wr 96 ⟨0x10e593,5,.sib 4 none 0 (.d8 96),64,.move (.reg 1)⟩ p10
    (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl rfl) rfl (fun _ => rfl) rfl
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ (by decide) (by decide)
  have p12 := rd 35 ⟨0x10e598,5,.sib 4 none 0 (.d8 35),64,1⟩ p11
    (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) (fun _ => rfl) rfl (by decide) (by decide)
  have p13 := wr 104 ⟨0x10e59d,5,.sib 4 none 0 (.d8 104),64,.move (.reg 1)⟩ p12
    (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl rfl) rfl (fun _ => rfl) rfl
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ (by decide) (by decide)
  have p14 := rd 43 ⟨0x10e5a2,5,.sib 4 none 0 (.d8 43),64,1⟩ p13
    (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) (fun _ => rfl) rfl (by decide) (by decide)
  have p15 := wr 112 ⟨0x10e5a7,5,.sib 4 none 0 (.d8 112),64,.move (.reg 1)⟩ p14
    (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl rfl) rfl (fun _ => rfl) rfl
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ (by decide) (by decide)
  have p16 := rd 51 ⟨0x10e5ac,5,.sib 4 none 0 (.d8 51),64,1⟩ p15
    (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) (fun _ => rfl) rfl (by decide) (by decide)
  have p17 := wr 120 ⟨0x10e5b1,5,.sib 4 none 0 (.d8 120),64,.move (.reg 1)⟩ p16
    (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl rfl) rfl (fun _ => rfl) rfl
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ (by decide) (by decide)
  have p18 := rd 57 ⟨0x10e5b6,5,.sib 4 none 0 (.d8 57),64,1⟩ p17
    (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) (fun _ => rfl) rfl (by decide) (by decide)
  have p19 := wr 126 ⟨0x10e5bb,5,.sib 4 none 0 (.d8 126),64,.move (.reg 1)⟩ p18
    (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl rfl) rfl (fun _ => rfl) rfl
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ (by decide) (by decide)
  have p20 := rd 80 ⟨0x10e5c0,5,.sib 4 none 0 (.d8 80),64,1⟩ p19
    (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) (fun _ => rfl) rfl (by decide) (by decide)
  have p21 := rd 88 ⟨0x10e5c5,5,.sib 4 none 0 (.d8 88),64,2⟩ p20
    (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) (fun _ => rfl) rfl (by decide) (by decide)
  have p22 := wr 167 ⟨0x10e5ca,8,.sib 4 none 0 (.d32 167),64,.move (.reg 1)⟩ p21
    (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl rfl) rfl (fun _ => rfl) rfl
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ (by decide) (by decide)
  have p23 := wr 175 ⟨0x10e5d2,8,.sib 4 none 0 (.d32 175),64,.move (.reg 2)⟩ p22
    (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl rfl) rfl (fun _ => rfl) rfl
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ (by decide) (by decide)
  have p24 := rd 96 ⟨0x10e5da,5,.sib 4 none 0 (.d8 96),64,1⟩ p23
    (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) (fun _ => rfl) rfl (by decide) (by decide)
  have p25 := wr 183 ⟨0x10e5df,8,.sib 4 none 0 (.d32 183),64,.move (.reg 1)⟩ p24
    (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl rfl) rfl (fun _ => rfl) rfl
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ (by decide) (by decide)
  have p26 := rd 104 ⟨0x10e5e7,5,.sib 4 none 0 (.d8 104),64,1⟩ p25
    (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) (fun _ => rfl) rfl (by decide) (by decide)
  have p27 := wr 191 ⟨0x10e5ec,8,.sib 4 none 0 (.d32 191),64,.move (.reg 1)⟩ p26
    (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl rfl) rfl (fun _ => rfl) rfl
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ (by decide) (by decide)
  have p28 := rd 112 ⟨0x10e5f4,5,.sib 4 none 0 (.d8 112),64,1⟩ p27
    (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) (fun _ => rfl) rfl (by decide) (by decide)
  have p29 := wr 199 ⟨0x10e5f9,8,.sib 4 none 0 (.d32 199),64,.move (.reg 1)⟩ p28
    (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl rfl) rfl (fun _ => rfl) rfl
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ (by decide) (by decide)
  have p30 := rd 120 ⟨0x10e601,5,.sib 4 none 0 (.d8 120),64,1⟩ p29
    (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) (fun _ => rfl) rfl (by decide) (by decide)
  have p31 := wr 207 ⟨0x10e606,8,.sib 4 none 0 (.d32 207),64,.move (.reg 1)⟩ p30
    (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl rfl) rfl (fun _ => rfl) rfl
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ (by decide) (by decide)
  have p32 := rd 126 ⟨0x10e60e,5,.sib 4 none 0 (.d8 126),64,1⟩ p31
    (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) (fun _ => rfl) rfl (by decide) (by decide)
  have p33 := wr 213 ⟨0x10e613,8,.sib 4 none 0 (.d32 213),64,.move (.reg 1)⟩ p32
    (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl rfl) rfl (fun _ => rfl) rfl
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ (by decide) (by decide)
  have p34 := wr 163 ⟨0x10e61b,7,.sib 4 none 0 (.d32 163),32,.move (.reg 0)⟩ p33
    (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl rfl) rfl (fun _ => rfl) rfl
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ (by decide) (by decide)
  have last : Sec1At v (tick+34) 0x10e622 := ⟨p34.paired,fun here => (p34.position here).1⟩
  have p35 : Sec1At v (tick+35) 0x10e625 := last.step key v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  exact p35.step key v rc ep call machine valid fp src (action := .keep) (by check_register_row) (fun _ h => h)

end ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
