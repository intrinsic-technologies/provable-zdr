import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.CanonicalSlot
import ProvableZdr.Gate.CryptoBridge.Walk.P256TableFacts
import P256.Proofs.Sec1.Affine.Uncompressed.Parse.XZeroMemory
import P256.Proofs.Sec1.Affine.Uncompressed.Parse.YZeroMemory
import P256.Proofs.Sec1.Affine.Uncompressed.Parse.Blocks.XLimbArguments
import P256.Proofs.Sec1.Affine.Uncompressed.Parse.Blocks.YLimbArguments

namespace ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open Prelude P256.Spec.Program P256.Spec.Program.Routines P256.Proofs.Program P256.Proofs.Sec1
open P256.Proofs.Sec1.Affine P256.Proofs.Sec1.Affine.Uncompressed.Parse P256.Proofs.Sec1.Affine.Uncompressed.Parse.Blocks
attribute [local instance] bodyBindings

local macro "arg_reg" : tactic =>
  `(tactic| exact RegisterEffect.deadRow rfl rfl (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => of_decide_eq_true rfl) rfl)

local macro "arg_step " pc:term : tactic =>
  `(tactic| apply RegisterEffect.DeadBlock.cons (next := $pc) (by arg_reg))

private theorem limbArguments (y : Bool) : RegisterEffect.DeadBlock table 6
    (if y then 0x11076d else 0x11093e) (if y then 0x11078b else 0x11095a) := by
  cases y
  · arg_step 0x110942
    arg_step 0x11094a
    arg_step 0x11094f
    arg_step 0x110954
    arg_step 0x110957
    exact .last (by arg_reg)
  · arg_step 0x110771
    arg_step 0x110779
    arg_step 0x11077e
    arg_step 0x110783
    arg_step 0x110788
    exact .last (by arg_reg)


/-- Save the canonicality bit, initialize the four-limb zero candidate on
the stack, and set up the selector's two pointers and four-limb lengths. -/
theorem affineZeroArguments (y : Bool) {h e ret state initial f g n m first j s t bytes live}
    {w : Wrapper} {args : (operation w).1} (image : (operation w).2.image = .p256)
    (key : (operation w).2.image ≠ .aesGcm) (v : EntryView e.after initial)
    (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (entered : Advances (returnBoundary initial) first initial s) (past : first ≤ j)
    (pre : AffineDecodePre s (returnBoundary initial) bytes)
    (inside : ∀ a, (Stack.region s 3360).Contains a → outerFrame w e a)
    (toT : Advances (returnBoundary initial) j initial t) (frame : Frame s t)
    (rip : t.RIP = if y then 0x110739 else 0x11090a)
    (base : BodyAt w key v j (if y then 0x110739 else 0x11090a) live) :
    ∃ z a, Advances (returnBoundary initial) 5 t z ∧
      ((if y then yZeroEffect else xZeroEffect) t).Holds t z ∧ Frame s z ∧
      Advances (returnBoundary initial) 6 z a ∧
      ((if y then yLimbArgumentsEffect else xLimbArgumentsEffect) z).Holds z a ∧ Frame s a ∧
      BodyAt w key v (j+11) (if y then 0x11078b else 0x11095a) (fun _ => False) := by
  have start : StackAt (w := w) (key := key) v s j (if y then 0x110739 else 0x11090a) live 760 :=
    ⟨base,fun here => by
      cases Option.some.inj (here.rawAdvances.1.symm.trans toT)
      exact frame.rsp⟩
  have save {tick} (x : ScalarStore) {value : StoreSource x.bits} (off disp : Nat)
      (loc : StackAt (w := w) (key := key) v s tick x.pc live 760) (earlier : first ≤ tick)
      (row : x.Registered table) (mov : x.op = .move value)
      (address : ∀ r : RamState, x.addr r = stackPtr r + BitVec.ofNat 64 disp) (sum : off+disp=760)
      (keep : RegisterEffect.PreservesStack table x.pc)
      (extent : x.bits / 8 ≤ off+8) (positive : 0 < x.bits / 8) :
      StackAt (w := w) (key := key) v s (tick+1) (x.pc+BitVec.ofNat 64 x.length) live 760 := by
    have next := RegisterEffect.AtPC.storeCalleeSlot key v rc ep call machine valid fp src entered earlier
      pre.stack inside x (forWrapper image (fun tbl => x.Registered tbl) row) mov loc.atPC (offset := off)
      (fun here => by
        rw [address,loc.position here,←sum,BitVec.ofNat_add,←BitVec.sub_sub]
        exact BitVec.sub_add_cancel _ _) (pre.avoids _ (by simp)) (by omega) extent positive
    exact ⟨next,RegisterEffect.AtPC.keepRegister (reg := 4) src loc.atPC next loc.position
      (forWrapper image (fun tbl => RegisterEffect.PreservesStack tbl x.pc) keep)⟩
  have zeros : StackAt (w := w) (key := key) v s (j+5) (if y then 0x11076d else 0x11093e) live 760 := by
    cases y
    · have p1 := save ⟨0x11090a,4,.sib 4 none 0 (.d8 48),8,.move (.reg 0)⟩ 712 48
        start (by omega) (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) rfl
        (fun _ => rfl) rfl ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ (by decide) (by decide)
      have p2 := save ⟨0x11090e,12,.sib 4 none 0 (.d32 400),64,.move (.imm 0)⟩ 360 400
        p1 (by omega) (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) rfl
        (fun _ => rfl) rfl ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ (by decide) (by decide)
      have p3 := save ⟨0x11091a,12,.sib 4 none 0 (.d32 392),64,.move (.imm 0)⟩ 368 392
        p2 (by omega) (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) rfl
        (fun _ => rfl) rfl ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ (by decide) (by decide)
      have p4 := save ⟨0x110926,12,.sib 4 none 0 (.d32 384),64,.move (.imm 0)⟩ 376 384
        p3 (by omega) (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) rfl
        (fun _ => rfl) rfl ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ (by decide) (by decide)
      have p5 := save ⟨0x110932,12,.sib 4 none 0 (.d32 376),64,.move (.imm 0)⟩ 384 376
        p4 (by omega) (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) rfl
        (fun _ => rfl) rfl ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ (by decide) (by decide)
      exact p5
    · have p1 := save ⟨0x110739,4,.sib 4 none 0 (.d8 48),8,.move (.reg 0)⟩ 712 48
        start (by omega) (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) rfl
        (fun _ => rfl) rfl ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ (by decide) (by decide)
      have p2 := save ⟨0x11073d,12,.sib 4 none 0 (.d32 192),64,.move (.imm 0)⟩ 568 192
        p1 (by omega) (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) rfl
        (fun _ => rfl) rfl ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ (by decide) (by decide)
      have p3 := save ⟨0x110749,12,.sib 4 none 0 (.d32 184),64,.move (.imm 0)⟩ 576 184
        p2 (by omega) (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) rfl
        (fun _ => rfl) rfl ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ (by decide) (by decide)
      have p4 := save ⟨0x110755,12,.sib 4 none 0 (.d32 176),64,.move (.imm 0)⟩ 584 176
        p3 (by omega) (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) rfl
        (fun _ => rfl) rfl ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ (by decide) (by decide)
      have p5 := save ⟨0x110761,12,.sib 4 none 0 (.d32 168),64,.move (.imm 0)⟩ 592 168
        p4 (by omega) (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) rfl
        (fun _ => rfl) rfl ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ (by decide) (by decide)
      exact p5
  have rows := StackAt.deadBlock key v rc ep call machine valid fp src
    (forWrapper image (fun tbl => RegisterEffect.DeadBlock tbl 6 _ _) (limbArguments y)) zeros
  cases y
  · obtain ⟨z,five,rd,_,ez⟩ := x_zero_correct_exact _ pre.outerBoundary t (readyToStep frame.machine frame.bindingsSupported)
      (programText_slice (programLoaded_codeIn frame.loaded) 0x1090a xZeroBytes (by decide) (by decide +kernel))
      (x_zero_pre pre frame rip)
    have st := x_zero_frame pre frame rd ez
    obtain ⟨a,six,rdA,_,ea⟩ := x_limb_arguments_correct_exact _ pre.outerBoundary z rd
      (programText_slice (programLoaded_codeIn st.loaded) 0x1093e xLimbArgumentsBytes (by decide) (by decide +kernel)) ez.rip
    exact ⟨z,a,five,ez,st,six,ea,st.after_registers rdA ea.agrees
      (by simp [xLimbArgumentsEffect,Effect.components,Component.Covers])
      (by simp [xLimbArgumentsEffect,Effect.components]),rows.atPC⟩
  · obtain ⟨z,five,rd,_,ez⟩ := y_zero_correct_exact _ pre.outerBoundary t (readyToStep frame.machine frame.bindingsSupported)
      (programText_slice (programLoaded_codeIn frame.loaded) 0x10739 yZeroBytes (by decide) (by decide +kernel))
      (y_zero_pre pre frame rip)
    have st := y_zero_frame pre frame rd ez
    obtain ⟨a,six,rdA,_,ea⟩ := y_limb_arguments_correct_exact _ pre.outerBoundary z rd
      (programText_slice (programLoaded_codeIn st.loaded) 0x1076d yLimbArgumentsBytes (by decide) (by decide +kernel)) ez.rip
    exact ⟨z,a,five,ez,st,six,ea,st.after_registers rdA ea.agrees
      (by simp [yLimbArgumentsEffect,Effect.components,Component.Covers])
      (by simp [yLimbArgumentsEffect,Effect.components]),rows.atPC⟩

end ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
