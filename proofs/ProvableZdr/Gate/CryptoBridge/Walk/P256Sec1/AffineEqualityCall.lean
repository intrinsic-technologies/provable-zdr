import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.AffineCompare
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.AffineBinaryCall
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.EquationSegments
import P256.Proofs.Sec1.Affine.Uncompressed.Curve.Compare

namespace ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open Prelude P256.Spec.Program P256.Spec.Program.Routines P256.Proofs.Program P256.Proofs.Field
open P256.Proofs.Sec1 P256.Proofs.Sec1.Affine P256.Proofs.Sec1.Affine.Uncompressed.Curve
attribute [local instance] bodyBindings

/-- Copy the two coordinates and compare both sides of the curve equation.
The equality routine reads the square through RDI and the equation through RSI. -/
theorem affineCompare (equal : FieldEqualityRows)
    {h e ret state initial f g n m first j s t bytes live}
    {w : Wrapper} {args : (operation w).1} (image : (operation w).2.image = .p256)
    (key : (operation w).2.image ≠ .aesGcm) (v : EntryView e.after initial) (rc : Reached installed h e.before)
    (ep : Endpoint installed h e.before state) (call : CryptoCall (operation w).2.image e ret)
    (machine : MachineReady initial) (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (entered : Advances (returnBoundary initial) first initial s) (past : first ≤ j)
    (toT : Advances (returnBoundary initial) j initial t) (pre : AffineDecodePre s (returnBoundary initial) bytes)
    (inside : ∀ a, (Stack.region s 3360).Contains a → outerFrame w e a)
    (equation : EquationReady s t bytes) (base : BodyAt w key v j 0x110b5a live) :
    ∃ n u, Advances (returnBoundary initial) n t u ∧ Compared s u bytes ∧
      BodyAt w key v (j+n) 0x110be5 (fun _ => False) := by
  obtain ⟨a,prior,frame,ip,si,di,hx,hy,finish⟩ := prepare_comparison pre equation
  have loc : StackAt (w := w) (key := key) v s j 0x110b5a live 760 :=
    ⟨base,fun here => by cases Option.some.inj (here.rawAdvances.1.symm.trans toT); exact equation.rsp⟩
  have segment {k pc next n flags} (row : StackBlock table 760 3360 n pc next) (later : first ≤ k)
      (pos : StackAt (w := w) (key := key) v s k pc flags 760) :=
    StackBlock.runWithin key v rc ep call machine valid fp src entered pre.stack inside
      (pre.avoids _ (by simp)) (by decide) (by decide)
      (forWrapper image (fun tbl => StackBlock tbl 760 3360 n pc next) row) later pos
  have copyX := segment outputXRows past loc
  have copyY := segment outputYRows (by omega) copyX
  have argsAt := segment compareArgsRows (by omega) copyY
  obtain ⟨c,one,cp,left,right,siC,diC,spC,retC,returnToCaller⟩ :=
    Equality.compare_entry pre frame ip si di hx hy
  have checked : StackPush.Registered table 0x110be0 0x1143f0 (.imm 0x110be5) :=
    StackPush.register rfl rfl rfl
  have push := StackAt.push key v rc ep call machine valid fp src entered (by omega) argsAt
    (forWrapper image (fun tbl => StackPush.Registered tbl 0x110be0 0x1143f0 (.imm 0x110be5)) checked)
    pre.stack (fun a hit page => pre.avoids _ (by simp) a hit (.inr page)) inside (by decide) (by decide)
  have subset := Equality.compareLayout.regions_within pre.stack spC siC diC
  obtain ⟨n,u,ran,res,eq,paired⟩ := equal _ _ w image args v rc ep call machine valid fp src
    ((toT.trans prior).trans one) (nestedEntry push.atPC) ⟨cp,left,right⟩ (by
      intro region hr
      apply affineStackCovers v rc ep call fp src pre inside region
      apply subset
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hr ⊢
      rcases hr with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)) (by
      intro address hit
      apply inside
      rcases hit with dst | stack
      · exact subset _ (by simp) address dst
      · exact subset _ (by simp) address stack)
  rw [retC] at paired
  exact ⟨18+1+n,u,(prior.trans one).trans ran,finish (returnToCaller res eq),
    by simpa only [Nat.add_assoc] using paired⟩

end ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
