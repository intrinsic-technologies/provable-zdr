import ProvableZdr.Gate.CryptoBridge.Walk.StackPreservation
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.InputLoad
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.AffineDispatch
import ProvableZdr.Gate.CryptoBridge.Walk.NestedStack
import P256.Proofs.Sec1.Affine.Uncompressed.Parse.Decoded

namespace ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open Prelude P256.Proofs.Program P256.Proofs.Sec1 P256.Proofs.Sec1.Affine P256.Proofs.Sec1.Affine.Uncompressed.Parse
attribute [local instance] bodyBindings

section
variable {h e ret state initial f g n m} {w : Wrapper} {args : (operation w).1}
variable (image : (operation w).2.image = .p256) (key : (operation w).2.image ≠ .aesGcm)
  (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
  (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
  (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
  (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
variable {first s bytes} (entered : Advances (returnBoundary initial) first initial s)
  (pre : AffineDecodePre s (returnBoundary initial) bytes) (read : v.Covers (registerRegion s .rsi 65))
  (inside : ∀ a, (Stack.region s 3360).Contains a → outerFrame w e a)

include image key v rc ep call machine valid fp src entered pre read inside in
/-- Read one uncompressed coordinate as four big-endian words and write its
little-endian limbs into the affine frame. The x and y copies use different
input registers and preserve the actual raw frame at their common boundary. -/
theorem affineCoordinate (y : Bool) {j t live}
    (prior : first ≤ j) (toT : Advances (returnBoundary initial) j initial t) (frame : Frame s t)
    (pc : t.RIP = if y then 0x110635 else 0x110820)
    (input : (if y then t.regValue .rsi else t.regValue .rbp) = s.regValue .rsi)
    (base : BodyAt w key v j (if y then 0x110635 else 0x110820) live) :
    ∃ u, Advances (returnBoundary initial) 12 t u ∧ Frame s u ∧
      BodyAt w key v (j+12) (if y then 0x110671 else 0x11085c) live := by
  let reg : BitVec 5 := if y then 6 else 5
  have start : InputAt w key v j (if y then 0x110635 else 0x110820) live reg (s.regValue .rsi) :=
    ⟨base,fun here => by
      cases Option.some.inj (here.rawAdvances.1.symm.trans toT)
      cases y <;> exact input⟩
  have limb {j reg pc} (off : Nat) (x : ScalarLoad)
      (st : InputAt w key v j pc live reg (s.regValue .rsi)) (ip : x.pc = pc) (earlier : first ≤ j)
      (row : x.Registered table) (fits : off + x.bits/8 ≤ 65)
      (addr : ∀ r : RamState, x.addr r = BitVec.add (r.GPR[gprIndex reg]) (BitVec.ofNat 64 off)) (other : x.dst ≠ reg) :
      InputAt w key v (j+1) (x.pc+BitVec.ofNat 64 x.length) live reg (s.regValue .rsi) :=
    InputAt.load key v rc ep call machine valid fp src x (forWrapper image (fun b => x.Registered b) row)
      (ip ▸ st) entered earlier pre.inputBounded pre.inputAllocated read fits addr other
  have loads : BodyAt w key v (j+8) (if y then 0x110651 else 0x11083c) live := by
    cases y
    · have p1 := limb 1 ⟨0x110820,4,.base 5 (.d8 1),64,0⟩ start rfl (by omega)
        (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) (by decide) (fun _ => rfl) (by decide)
      have p2 := limb 9 ⟨0x110824,4,.base 5 (.d8 9),64,1⟩ p1 rfl (by omega)
        (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) (by decide) (fun _ => rfl) (by decide)
      have p3 := limb 17 ⟨0x110828,4,.base 5 (.d8 17),64,6⟩ p2 rfl (by omega)
        (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) (by decide) (fun _ => rfl) (by decide)
      have p4 := limb 25 ⟨0x11082c,4,.base 5 (.d8 25),64,2⟩ p3 rfl (by omega)
        (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) (by decide) (fun _ => rfl) (by decide)
      have p5 : BodyAt w key v (j+5) 0x110833 live := p4.base.step key v rc ep call machine valid fp src
        (action := .keep) (forWrapper image (fun b => RegisterEffect.Registered b _ _ _) (by check_register_row)) (fun _ h => h)
      have p6 : BodyAt w key v (j+6) 0x110836 live := p5.step key v rc ep call machine valid fp src
        (action := .keep) (forWrapper image (fun b => RegisterEffect.Registered b _ _ _) (by check_register_row)) (fun _ h => h)
      have p7 : BodyAt w key v (j+7) 0x110839 live := p6.step key v rc ep call machine valid fp src
        (action := .keep) (forWrapper image (fun b => RegisterEffect.Registered b _ _ _) (by check_register_row)) (fun _ h => h)
      have p8 : BodyAt w key v (j+8) 0x11083c live := p7.step key v rc ep call machine valid fp src
        (action := .keep) (forWrapper image (fun b => RegisterEffect.Registered b _ _ _) (by check_register_row)) (fun _ h => h)
      exact p8
    · have p1 := limb 33 ⟨0x110635,4,.base 6 (.d8 33),64,0⟩ start rfl (by omega)
        (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) (by decide) (fun _ => rfl) (by decide)
      have p2 := limb 41 ⟨0x110639,4,.base 6 (.d8 41),64,1⟩ p1 rfl (by omega)
        (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) (by decide) (fun _ => rfl) (by decide)
      have p3 := limb 49 ⟨0x11063d,4,.base 6 (.d8 49),64,7⟩ p2 rfl (by omega)
        (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) (by decide) (fun _ => rfl) (by decide)
      have p4 := limb 57 ⟨0x110641,4,.base 6 (.d8 57),64,2⟩ p3 rfl (by omega)
        (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) (by decide) (fun _ => rfl) (by decide)
      have p5 : BodyAt w key v (j+5) 0x110648 live := p4.base.step key v rc ep call machine valid fp src
        (action := .keep) (forWrapper image (fun b => RegisterEffect.Registered b _ _ _) (by check_register_row)) (fun _ h => h)
      have p6 : BodyAt w key v (j+6) 0x11064b live := p5.step key v rc ep call machine valid fp src
        (action := .keep) (forWrapper image (fun b => RegisterEffect.Registered b _ _ _) (by check_register_row)) (fun _ h => h)
      have p7 : BodyAt w key v (j+7) 0x11064e live := p6.step key v rc ep call machine valid fp src
        (action := .keep) (forWrapper image (fun b => RegisterEffect.Registered b _ _ _) (by check_register_row)) (fun _ h => h)
      have p8 : BodyAt w key v (j+8) 0x110651 live := p7.step key v rc ep call machine valid fp src
        (action := .keep) (forWrapper image (fun b => RegisterEffect.Registered b _ _ _) (by check_register_row)) (fun _ h => h)
      exact p8
  obtain ⟨a,eight,frameA,held⟩ := load_correct_exact y pre frame pc input
  have loc : StackAt (w := w) (key := key) v s (j+8) (if y then 0x110651 else 0x11083c) live 760 :=
    ⟨loads,fun here => by cases Option.some.inj (here.rawAdvances.1.symm.trans (toT.trans eight)); exact frameA.rsp⟩
  have mov {k pc} (disp off : Nat) (x : ScalarStore) {val : StoreSource x.bits}
      (st : StackAt (w := w) (key := key) v s k pc live 760) (ip : x.pc = pc) (earlier : first ≤ k)
      (row : x.Registered table) (move : x.op = .move val)
      (addr : ∀ r : RamState, x.addr r = stackPtr r + BitVec.ofNat 64 disp) (slot : 760 = off+disp)
      (fit : off ≤ 3360) (extent : x.bits/8 ≤ off+8) (pos : 0 < x.bits/8)
      (keep : RegisterEffect.PreservesStack table pc) :
      StackAt (w := w) (key := key) v s (k+1) (x.pc+BitVec.ofNat 64 x.length) live 760 := by
    subst pc
    have after := RegisterEffect.AtPC.storeCalleeSlot key v rc ep call machine valid fp src entered earlier pre.stack inside x
      (forWrapper image (fun b => x.Registered b) row) move st.atPC (offset := off) (fun {r p k} here => by
        rw [addr,st.position here,slot,BitVec.ofNat_add,← BitVec.sub_sub]
        exact BitVec.sub_add_cancel _ _) (pre.avoids _ (by simp)) fit extent pos
    exact ⟨after,RegisterEffect.AtPC.keepRegister src st.atPC after st.position (forWrapper image (fun b =>
      RegisterEffect.PreservesStack b x.pc) keep)⟩
  have stores : BodyAt w key v (j+12) (if y then 0x110671 else 0x11085c) live := by
    cases y
    · have q1 := mov 168 592 ⟨0x11083c,8,.sib 4 none 0 (.d32 168),64,.move (.reg 2)⟩ loc rfl (by omega)
        (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl rfl) rfl (fun _ => rfl) rfl (by decide) (by decide) (by decide)
        ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
      have q2 := mov 176 584 ⟨0x110844,8,.sib 4 none 0 (.d32 176),64,.move (.reg 6)⟩ q1 rfl (by omega)
        (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl rfl) rfl (fun _ => rfl) rfl (by decide) (by decide) (by decide)
        ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
      have q3 := mov 184 576 ⟨0x11084c,8,.sib 4 none 0 (.d32 184),64,.move (.reg 1)⟩ q2 rfl (by omega)
        (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl rfl) rfl (fun _ => rfl) rfl (by decide) (by decide) (by decide)
        ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
      have q4 := mov 192 568 ⟨0x110854,8,.sib 4 none 0 (.d32 192),64,.move (.reg 0)⟩ q3 rfl (by omega)
        (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl rfl) rfl (fun _ => rfl) rfl (by decide) (by decide) (by decide)
        ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
      exact q4.atPC
    · have q1 := mov 168 592 ⟨0x110651,8,.sib 4 none 0 (.d32 168),64,.move (.reg 2)⟩ loc rfl (by omega)
        (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl rfl) rfl (fun _ => rfl) rfl (by decide) (by decide) (by decide)
        ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
      have q2 := mov 176 584 ⟨0x110659,8,.sib 4 none 0 (.d32 176),64,.move (.reg 7)⟩ q1 rfl (by omega)
        (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl rfl) rfl (fun _ => rfl) rfl (by decide) (by decide) (by decide)
        ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
      have q3 := mov 184 576 ⟨0x110661,8,.sib 4 none 0 (.d32 184),64,.move (.reg 1)⟩ q2 rfl (by omega)
        (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl rfl) rfl (fun _ => rfl) rfl (by decide) (by decide) (by decide)
        ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
      have q4 := mov 192 568 ⟨0x110669,8,.sib 4 none 0 (.d32 192),64,.move (.reg 0)⟩ q3 rfl (by omega)
        (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl rfl) rfl (fun _ => rfl) rfl (by decide) (by decide) (by decide)
        ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
      exact q4.atPC
  have ipA : a.RIP = if y then 0x110651 else 0x11083c := by cases y <;> exact held.rip
  obtain ⟨u,four,frameU,_⟩ := store_correct_exact y pre frameA ipA
  exact ⟨u,eight.trans four,frameU,stores⟩

end
end ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
