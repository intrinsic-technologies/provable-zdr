import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.CanonicalSlot
import ProvableZdr.Gate.CryptoBridge.Walk.P256TableFacts

namespace ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open Prelude P256.Proofs.Program P256.Proofs.Sec1
attribute [local instance] bodyBindings

local macro "canonical_reg" : tactic =>
  `(tactic| exact RegisterEffect.deadRow rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ => of_decide_eq_true rfl) rfl)

local macro "canonical_step " target:term : tactic =>
  `(tactic| apply RegisterEffect.DeadBlock.cons (next := $target) (by canonical_reg))

/-- Each coordinate is compared with the field modulus. The borrow moves
through the one stack word at entry RSP minus 744 and the final load reads
its low byte. All register-only intervals preserve the nested frame. -/
theorem affineCanonicalRows (y : Bool) {h e ret state initial f g n m j first s bytes live}
    {w : Wrapper} {args : (operation w).1} (image : (operation w).2.image = .p256) (key : (operation w).2.image ≠ .aesGcm)
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (entered : Advances (returnBoundary initial) first initial s) (past : first ≤ j)
    (pre : AffineDecodePre s (returnBoundary initial) bytes) (inside : ∀ a, (Stack.region s 3360).Contains a → outerFrame w e a)
    (start : StackAt (w := w) (key := key) v s j (if y then 0x110671 else 0x11085c) live 760) :
    StackAt (w := w) (key := key) v s (j+(if y then 37 else 33)) (if y then 0x110704 else 0x1108d8) (fun _ => False) 760 := by
  have regs {k pc stop flags n} (atPC : StackAt (w := w) (key := key) v s k pc flags 760)
      (rows : RegisterEffect.DeadBlock table n pc stop) :=
    StackAt.deadBlock key v rc ep call machine valid fp src
      (forWrapper image (fun t => RegisterEffect.DeadBlock t n pc stop) rows) atPC
  have save {k pc flags} (reg : BitVec 5) (atPC : StackAt (w := w) (key := key) v s k pc flags 760)
      (earlier : first ≤ k) (row : (ScalarStore.mk pc 5 (.sib 4 none 0 (.d8 16)) 64 (.move (.reg reg))).Registered table)
      (keep : RegisterEffect.PreservesStack table pc) :=
    StackAt.saveBorrow key v rc ep call machine valid fp src entered pre inside earlier atPC
      (forWrapper image (fun t => (ScalarStore.mk pc 5 (.sib 4 none 0 (.d8 16)) 64 (.move (.reg reg))).Registered t) row)
      (forWrapper image (fun t => RegisterEffect.PreservesStack t pc) keep)
  have sub {k pc flags} (reg : BitVec 5) (atPC : StackAt (w := w) (key := key) v s k pc flags 760)
      (earlier : first ≤ k) (row : ArithmeticLoad.Registered table ⟨pc,5,.sib 4 none 0 (.d8 16),64,reg⟩ .sub)
      (keep : RegisterEffect.PreservesStack table pc) :=
    StackAt.subtractBorrow key v rc ep call machine valid fp src entered pre inside earlier atPC
      (forWrapper image (fun t => ArithmeticLoad.Registered t ⟨pc,5,.sib 4 none 0 (.d8 16),64,reg⟩ .sub) row)
      (forWrapper image (fun t => RegisterEffect.PreservesStack t pc) keep)
  have byte {k pc flags} (len : Nat) (reg : BitVec 5) (atPC : StackAt (w := w) (key := key) v s k pc flags 760)
      (earlier : first ≤ k) (row : (ScalarLoad.mk pc len (.sib 4 none 0 (.d8 16)) 8 reg).Registered table)
      (keep : RegisterEffect.PreservesStack table pc) :=
    StackAt.loadBorrow key v rc ep call machine valid fp src entered pre inside earlier atPC
      (forWrapper image (fun t => (ScalarLoad.mk pc len (.sib 4 none 0 (.d8 16)) 8 reg).Registered t) row)
      (forWrapper image (fun t => RegisterEffect.PreservesStack t pc) keep)
  cases y with
  | false =>
    have p4 := regs (n := 4) (stop := 0x11086a) start (by
      canonical_step 0x110860
      canonical_step 0x110863
      canonical_step 0x110866
      exact .last (by canonical_reg))
    have p5 := save 2 p4 (by omega) (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl rfl)
      ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
    have p7 := regs (n := 2) (stop := 0x110876) p5 (by
      canonical_step 0x110874
      exact .last (by canonical_reg))
    have p8 := sub 7 p7 (by omega) (ArithmeticLoad.register rfl rfl rfl rfl)
      ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
    have p14 := regs (n := 6) (stop := 0x11088f) p8 (by
      canonical_step 0x11087f
      canonical_step 0x110882
      canonical_step 0x110885
      canonical_step 0x110888
      canonical_step 0x11088b
      exact .last (by canonical_reg))
    have p15 := save 6 p14 (by omega) (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl rfl)
      ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
    have p16 := regs (n := 1) (stop := 0x110896) p15 (by
      exact .last (by canonical_reg))
    have p17 := sub 6 p16 (by omega) (ArithmeticLoad.register rfl rfl rfl rfl)
      ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
    have p22 := regs (n := 5) (stop := 0x1108ac) p17 (by
      canonical_step 0x11089f
      canonical_step 0x1108a2
      canonical_step 0x1108a5
      canonical_step 0x1108a8
      exact .last (by canonical_reg))
    have p23 := save 1 p22 (by omega) (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl rfl)
      ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
    have p24 := sub 13 p23 (by omega) (ArithmeticLoad.register rfl rfl rfl rfl)
      ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
    have p30 := regs (n := 6) (stop := 0x1108ca) p24 (by
      canonical_step 0x1108ba
      canonical_step 0x1108bd
      canonical_step 0x1108c0
      canonical_step 0x1108c3
      canonical_step 0x1108c6
      exact .last (by canonical_reg))
    have p31 := save 0 p30 (by omega) (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl rfl)
      ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
    have p32 := byte 5 5 p31 (by omega) (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl)
      ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
    have p33 := regs (n := 1) (stop := 0x1108d8) p32 (by
      exact .last (by canonical_reg))
    exact p33
  | true =>
    have p4 := regs (n := 4) (stop := 0x11067f) start (by
      canonical_step 0x110675
      canonical_step 0x110678
      canonical_step 0x11067b
      exact .last (by canonical_reg))
    have p5 := save 2 p4 (by omega) (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl rfl)
      ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
    have p7 := regs (n := 2) (stop := 0x11068c) p5 (by
      canonical_step 0x110689
      exact .last (by canonical_reg))
    have p8 := sub 8 p7 (by omega) (ArithmeticLoad.register rfl rfl rfl rfl)
      ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
    have p15 := regs (n := 7) (stop := 0x1106af) p8 (by
      canonical_step 0x110695
      canonical_step 0x11069f
      canonical_step 0x1106a2
      canonical_step 0x1106a5
      canonical_step 0x1106a8
      canonical_step 0x1106ab
      exact .last (by canonical_reg))
    have p16 := save 7 p15 (by omega) (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl rfl)
      ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
    have p17 := regs (n := 1) (stop := 0x1106b6) p16 (by
      exact .last (by canonical_reg))
    have p18 := sub 7 p17 (by omega) (ArithmeticLoad.register rfl rfl rfl rfl)
      ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
    have p23 := regs (n := 5) (stop := 0x1106cc) p18 (by
      canonical_step 0x1106bf
      canonical_step 0x1106c2
      canonical_step 0x1106c5
      canonical_step 0x1106c8
      exact .last (by canonical_reg))
    have p24 := save 1 p23 (by omega) (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl rfl)
      ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
    have p25 := regs (n := 1) (stop := 0x1106d3) p24 (by
      exact .last (by canonical_reg))
    have p26 := sub 1 p25 (by omega) (ArithmeticLoad.register rfl rfl rfl rfl)
      ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
    have p34 := regs (n := 8) (stop := 0x1106f5) p26 (by
      canonical_step 0x1106db
      canonical_step 0x1106df
      canonical_step 0x1106e5
      canonical_step 0x1106e8
      canonical_step 0x1106eb
      canonical_step 0x1106ee
      canonical_step 0x1106f1
      exact .last (by canonical_reg))
    have p35 := save 0 p34 (by omega) (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl rfl)
      ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
    have p36 := byte 6 14 p35 (by omega) (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl)
      ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
    have p37 := regs (n := 1) (stop := 0x110704) p36 (by
      exact .last (by canonical_reg))
    exact p37

end ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
