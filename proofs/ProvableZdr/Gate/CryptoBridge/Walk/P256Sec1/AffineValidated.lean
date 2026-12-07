import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.AffineChoice
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.AffineValidityByte
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.EquationSegments
import P256.Proofs.Sec1.Affine.Uncompressed.Curve.Finish

namespace ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open Prelude P256.Spec.Program P256.Spec.Program.Routines P256.Proofs.Program P256.Proofs.Field
open P256.Proofs.Sec1 P256.Proofs.Sec1.Affine P256.Proofs.Sec1.Affine.Uncompressed.Curve
attribute [local instance] bodyBindings

open P256.Proofs.Sec1.Affine.Uncompressed
open scoped StackBlock

private theorem flagsXRows : StackBlock table 760 3360 2 0x110be5 0x110beb := by
  stack_reg 0x110be8
  stack_reg 0x110beb
  exact .stop

/-- Mask the equality result with both coordinates' canonicality flags.
Each validity helper performs its own spill and returns to the next mask. -/
theorem affineValidated
    {h e ret state initial f g n m first j s t bytes live}
    {w : Wrapper} {args : (operation w).1} (image : (operation w).2.image = .p256)
    (key : (operation w).2.image ≠ .aesGcm) (v : EntryView e.after initial) (rc : Reached installed h e.before)
    (ep : Endpoint installed h e.before state) (call : CryptoCall (operation w).2.image e ret)
    (machine : MachineReady initial) (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (entered : Advances (returnBoundary initial) first initial s) (past : first ≤ j)
    (toT : Advances (returnBoundary initial) j initial t) (pre : AffineDecodePre s (returnBoundary initial) bytes)
    (inside : ∀ a, (Stack.region s 3360).Contains a → outerFrame w e a)
    (compared : Compared s t bytes) (base : BodyAt w key v j 0x110be5 live) :
    ∃ u, Advances (returnBoundary initial) 16 t u ∧ Validated s u bytes ∧
      BodyAt w key v (j+16) 0x110bfc (fun _ => False) := by
  have loc : StackAt (w := w) (key := key) v s j 0x110be5 live 760 :=
    ⟨base,fun here => by cases Option.some.inj (here.rawAdvances.1.symm.trans toT); exact compared.rsp⟩
  have xAt := StackBlock.runWithin key v rc ep call machine valid fp src entered pre.stack inside
    (pre.avoids _ (by simp)) (by decide) (by decide)
    (forWrapper image (fun tbl => StackBlock tbl 760 3360 2 0x110be5 0x110beb) flagsXRows) past loc
  obtain ⟨a,two,sa,ipa,_,_⟩ := flagsX_execute pre compared.toFrameState compared.rip
  have toA := toT.trans two
  have maskX := choiceWithin image key v rc ep call machine valid fp src entered (by omega) toA
    pre.toCalleePre inside sa (by decide) (by decide) (by decide) 0x10beb 0x8480 0x110bf0
    (by decide) (by decide +kernel) (by decide) ipa rfl (StackPush.register rfl rfl rfl) xAt.atPC
  obtain ⟨b,six,sb,ipb,_,_⟩ := Compressed.choice pre sa 0x10beb 0x8480
    (by decide) (by decide +kernel) (by decide) ipa
  have toB := toA.trans six
  have locB : StackAt (w := w) (key := key) v s (j+8) 0x110bf0 (fun _ => False) 760 :=
    ⟨maskX,fun here => by cases Option.some.inj (here.rawAdvances.1.symm.trans toB); exact sb.rsp⟩
  have maskY := affineValidityByte image key v rc ep call machine valid fp src entered (by omega) pre.toCalleePre inside locB
  have arg : BodyAt w key v (j+10) 0x110bf7 (fun _ => False) :=
    maskY.step key v rc ep call machine valid fp src (action := .keep)
      (forWrapper image (fun tbl => RegisterEffect.Registered tbl 0x110bf4 0x110bf7 .keep) (by check_register_row))
      (fun _ h => h.elim)
  obtain ⟨c,twoC,sc,ipc,_,_⟩ := flagsY_execute pre sb ipb
  have last := choiceWithin image key v rc ep call machine valid fp src entered (by omega) (toB.trans twoC)
    pre.toCalleePre inside sc (by decide) (by decide) (by decide) 0x10bf7 0x8474 0x110bfc
    (by decide) (by decide +kernel) (by decide) ipc rfl (StackPush.register rfl rfl rfl) arg
  obtain ⟨u,ran,value⟩ := finish_execute_exact pre compared
  exact ⟨u,ran,value,last⟩

end ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
