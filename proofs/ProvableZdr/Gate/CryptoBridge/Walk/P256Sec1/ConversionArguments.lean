import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.AffineMontgomeryCall
import P256.Proofs.Sec1.Affine.Uncompressed.Parse.Memory
import P256.Proofs.Sec1.Affine.Uncompressed.Parse.Blocks.XConversionArguments
import P256.Proofs.Sec1.Affine.Uncompressed.Parse.Blocks.YConversionArguments

namespace ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open Prelude P256.Spec.Program P256.Spec.Program.Routines P256.Proofs.Program
open P256.Proofs.Sec1 P256.Proofs.Sec1.Affine P256.Proofs.Sec1.Affine.Uncompressed.Parse
open P256.Proofs.Sec1.Affine.Uncompressed.Parse.Blocks
attribute [local instance] bodyBindings

local macro "arg_reg" : tactic =>
  `(tactic| exact RegisterEffect.deadRow rfl rfl (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => of_decide_eq_true rfl) rfl)

local macro "arg_step " pc:term : tactic =>
  `(tactic| apply RegisterEffect.DeadBlock.cons (next := $pc) (by arg_reg))

private theorem conversionArgumentRows (y : Bool) : RegisterEffect.DeadBlock table (if y then 7 else 6)
    (if y then 0x110704 else 0x1108d8) (if y then 0x11072b else 0x1108fc) := by
  cases y
  · arg_step 0x1108dd
    arg_step 0x1108e5
    arg_step 0x1108eb
    arg_step 0x1108ee
    arg_step 0x1108f5
    exact .last (by arg_reg)
  · arg_step 0x110709
    arg_step 0x110711
    arg_step 0x110717
    arg_step 0x11071a
    arg_step 0x11071d
    arg_step 0x110724
    exact .last (by arg_reg)

/-- Establish both operand pointers, the linked constants, and the inverse
limb before the coordinate's call to the shared Montgomery multiplier. -/
theorem affineConversionArguments (y : Bool) {h e ret state initial f g n m j s t bytes live}
    {w : Wrapper} {args : (operation w).1} (image : (operation w).2.image = .p256)
    (key : (operation w).2.image ≠ .aesGcm) (v : EntryView e.after initial)
    (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (pre : AffineDecodePre s (returnBoundary initial) bytes) (toT : Advances (returnBoundary initial) j initial t)
    (frame : Frame s t) (rip : t.RIP = if y then 0x110704 else 0x1108d8)
    (base : BodyAt w key v j (if y then 0x110704 else 0x1108d8) live) :
    let count := if y then 7 else 6
    let pc : BitVec 64 := if y then 0x11072b else 0x1108fc
    ∃ a, Advances (returnBoundary initial) count t a ∧ Frame s a ∧ a.RIP = pc ∧
      a.regValue .rsi = stackPtr s-592 ∧ a.regValue .rdi = stackPtr s-744 ∧
      a.regValue .rdx = 0x202dc8 ∧ a.regValue .rcx = 0x202d88 ∧ a.regValue .r8 = 1 ∧
      a.external = t.external ∧ ((if y then yConversionArgumentsEffect else xConversionArgumentsEffect) t).Holds t a ∧
      BodyAt w key v (j+count) pc (fun _ => False) := by
  intro count pc
  have loc : StackAt (w := w) (key := key) v s j (if y then 0x110704 else 0x1108d8) live 760 :=
    ⟨base,fun here => by
      cases Option.some.inj (here.rawAdvances.1.symm.trans toT)
      exact frame.rsp⟩
  have rows := StackAt.deadBlock key v rc ep call machine valid fp src
    (forWrapper image (fun tbl => RegisterEffect.DeadBlock tbl count _ pc) (conversionArgumentRows y)) loc
  cases y with
  | false =>
    obtain ⟨a,run,rd,_,held⟩ := x_conversion_arguments_correct_exact _ pre.outerBoundary t
      (readyToStep frame.machine frame.bindingsSupported)
      (programText_slice (programLoaded_codeIn frame.loaded) 0x108d8 xConversionArgumentsBytes (by decide) (by decide +kernel)) rip
    exact ⟨a,run,frame.after_registers rd held.agrees
      (by simp [xConversionArgumentsEffect,Effect.components,Component.Covers])
      (by simp [xConversionArgumentsEffect,Effect.components]),held.rip,
      held.writes.2.1.trans (stack_address frame (by decide)),
      held.writes.2.2.2.1.trans (stack_address frame (by decide)),held.writes.2.2.2.2.1,held.writes.2.2.2.2.2,held.writes.2.2.1,
      held.agrees.external (by simp [xConversionArgumentsEffect,Effect.components,Component.Covers]),held,rows.atPC⟩
  | true =>
    obtain ⟨a,run,rd,_,held⟩ := y_conversion_arguments_correct_exact _ pre.outerBoundary t
      (readyToStep frame.machine frame.bindingsSupported)
      (programText_slice (programLoaded_codeIn frame.loaded) 0x10704 yConversionArgumentsBytes (by decide) (by decide +kernel)) rip
    exact ⟨a,run,frame.after_registers rd held.agrees
      (by simp [yConversionArgumentsEffect,Effect.components,Component.Covers])
      (by simp [yConversionArgumentsEffect,Effect.components]),held.rip,
      held.writes.2.2.2.2.1.trans (stack_address frame (by decide)),
      held.writes.1.trans (stack_address frame (by decide)),held.writes.2.2.2.2.2.1,held.writes.2.2.2.2.2.2,held.writes.2.2.1,
      held.agrees.external (by simp [yConversionArgumentsEffect,Effect.components,Component.Covers]),held,rows.atPC⟩

end ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
