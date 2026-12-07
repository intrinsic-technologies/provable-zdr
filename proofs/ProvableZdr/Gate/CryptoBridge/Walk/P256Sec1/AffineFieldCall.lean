import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.AffineField
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.AffineBinaryCall
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.FieldSetupRows
import P256.Proofs.Sec1.Affine.Uncompressed.Parse.YFinished
import P256.Proofs.Sec1.Affine.Uncompressed.Parse.XFinished

namespace ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open Prelude P256.Spec P256.Spec.Program P256.Spec.Program.Routines P256.Proofs.Program P256.Proofs.Field
open P256.Proofs.Sec1 P256.Proofs.Sec1.Affine P256.Proofs.Sec1.Affine.Uncompressed.Parse
attribute [local instance] bodyBindings

/-- Copy and mask the parsed coordinate, then execute the final field selection
in its own stack frame and return to the parser. -/
theorem affineField (select : FieldSelectRows) (y : Bool) {h e ret state initial f g n m first j s t bytes x live}
    {w : Wrapper} {args : (operation w).1} (image : (operation w).2.image = .p256)
    (key : (operation w).2.image ≠ .aesGcm) (v : EntryView e.after initial) (rc : Reached installed h e.before)
    (ep : Endpoint installed h e.before state) (call : CryptoCall (operation w).2.image e ret)
    (machine : MachineReady initial) (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (entered : Advances (returnBoundary initial) first initial s) (past : first ≤ j)
    (toT : Advances (returnBoundary initial) j initial t) (pre : AffineDecodePre s (returnBoundary initial) bytes)
    (inside : ∀ a, (Stack.region s 3360).Contains a → outerFrame w e a) (frame : Frame s t)
    (rip : t.RIP = if y then 0x110790 else 0x11095f)
    (value : MontgomeryAt t (stackPtr s-BitVec.ofNat 64 (if y then 592 else 384)) (Uncompressed.canonical x))
    (range : (if y then t.regValue .r14 else t.regValue .r15) = (if x < Operations.domain.p then 1 else 0))
    (base : BodyAt w key v j (if y then 0x110790 else 0x11095f) live) :
    let resume : BitVec 64 := if y then 0x110820 else 0x1109fa
    ∃ n u, Advances (returnBoundary initial) n t u ∧ Frame s u ∧ u.RIP = resume ∧
      FinishedAt y s t u x ∧ BodyAt w key v (j+n) resume (fun _ => False) := by
  intro resume
  have loc : StackAt (w := w) (key := key) v s j (if y then 0x110790 else 0x11095f) live 760 :=
    ⟨base,fun here => by cases Option.some.inj (here.rawAdvances.1.symm.trans toT); exact frame.rsp⟩
  let count := if y then 19 else 18
  let pc : BitVec 64 := if y then 0x11081b else 0x1109f5
  have rows : StackBlock table 760 3360 count (if y then 0x110790 else 0x11095f) pc := by
    cases y
    · exact xFieldSetup
    · exact yFieldSetup
  have atA := StackBlock.runWithin key v rc ep call machine valid fp src entered pre.stack inside
    (pre.avoids _ (by simp)) (by decide) (by decide)
    (forWrapper image (fun tbl => StackBlock tbl 760 3360 count _ pc) rows) past loc
  have prepared : ∃ a, Advances (returnBoundary initial) count t a ∧ Frame s a ∧ a.RIP = pc ∧
      FieldSelectionArgs y s a x ∧ AfterFieldSelection y s t a x := by
    cases y
    · exact x_field_setup pre frame rip value range
    · exact y_field_setup pre frame rip value range
  obtain ⟨a,setup,frameA,ipA,operands,finish⟩ := prepared
  have choice : (a.regValue .rcx).setWidth 8 = if decide (x < Operations.domain.p) then 1 else 0 := by
    rw [operands.choice]
    split <;> simp_all
  cases y
  · obtain ⟨n,u,ran,frameU,ipU,result,abi,kept,_,endAt⟩ :=
      affineBinary (select (decide (x < Operations.domain.p))) xSelectSite image key v rc ep call machine valid fp src
        entered (by omega) (toT.trans setup) pre inside frameA ipA operands.left operands.right operands.dest
        operands.zero operands.value choice atA.atPC (StackPush.register rfl rfl rfl)
    exact ⟨_,u,setup.trans ran,frameU,ipU,finish u result abi kept,by
      change BodyAt w key v _ 0x1109fa (fun _ => False) at endAt ⊢
      simpa only [Nat.add_assoc] using endAt⟩
  · obtain ⟨n,u,ran,frameU,ipU,result,abi,kept,_,endAt⟩ :=
      affineBinary (select (decide (x < Operations.domain.p))) ySelectSite image key v rc ep call machine valid fp src
        entered (by omega) (toT.trans setup) pre inside frameA ipA operands.left operands.right operands.dest
        operands.zero operands.value choice atA.atPC (StackPush.register rfl rfl rfl)
    exact ⟨_,u,setup.trans ran,frameU,ipU,finish u result abi kept,by
      change BodyAt w key v _ 0x110820 (fun _ => False) at endAt ⊢
      simpa only [Nat.add_assoc] using endAt⟩

end ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
