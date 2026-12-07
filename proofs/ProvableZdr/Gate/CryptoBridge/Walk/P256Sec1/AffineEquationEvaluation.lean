import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.AffineEquation
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.AffineBinaryCall
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.EquationSegments
import P256.Proofs.Sec1.Affine.Uncompressed.Curve.Arithmetic

namespace ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open Prelude P256.Spec.Program P256.Proofs.Program P256.Proofs.Sec1 P256.Proofs.Sec1.Affine
open P256.Proofs.Sec1.Affine.Uncompressed P256.Proofs.Sec1.Affine.Uncompressed.Curve
attribute [local instance] bodyBindings

/-- Evaluate both sides of the P-256 equation on the parser's actual stack.
The four multiplications and two additions return to their measured call sites. -/
theorem affineEquation (multiply : FieldMultiplyRows) (add : FieldAdditionRows)
    {h e ret state initial f g n m first j s t bytes live}
    {w : Wrapper} {args : (operation w).1} (image : (operation w).2.image = .p256)
    (key : (operation w).2.image ≠ .aesGcm) (v : EntryView e.after initial)
    (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (entered : Advances (returnBoundary initial) first initial s) (past : first ≤ j)
    (toT : Advances (returnBoundary initial) j initial t) (pre : AffineDecodePre s (returnBoundary initial) bytes)
    (inside : ∀ a, (Stack.region s 3360).Contains a → outerFrame w e a)
    (parsed : Parsed s t bytes) (base : BodyAt w key v j 0x1109fa live) :
    ∃ n u, Advances (returnBoundary initial) n t u ∧ EquationReady s u bytes ∧
      BodyAt w key v (j+n) 0x110b5a (fun _ => False) := by
  let track (k : Nat) (u : RamState) := Advances (returnBoundary initial) k t u ∧
    BodyAt w key v (j+k) u.RIP (fun _ => False)
  have walk : EquationWalk s (returnBoundary initial) track := by
    constructor
    · intro k n pc stop a u segment mark frame ip ran next
      obtain ⟨path,atA⟩ := mark
      have loc : StackAt (w := w) (key := key) v s (j+k) pc (fun _ => False) 760 :=
        ⟨ip ▸ atA,fun here => by cases Option.some.inj (here.rawAdvances.1.symm.trans (toT.trans path)); exact frame.rsp⟩
      have endAt := StackBlock.runWithin key v rc ep call machine valid fp src entered pre.stack inside
        (pre.avoids _ (by simp)) (by decide) (by decide) (forWrapper image (fun tbl => StackBlock tbl 760 3360 n pc stop)
          (equationSegmentRows segment)) (by omega) loc
      exact ⟨path.trans ran,by simpa only [next,Nat.add_assoc] using endAt.atPC⟩
    · intro k a entry reserve x y op site measured mark frame ip left right dest hx hy
      obtain ⟨path,atA⟩ := mark
      have rows : BinaryFieldRows entry reserve (fun _ => True) op := by cases measured <;> first | exact multiply | exact add
      have checked : StackPush.Registered table (Extracted.textAddress+BitVec.ofNat 64 site.codeOffset) entry
          (.imm (Extracted.textAddress+BitVec.ofNat 64 site.codeOffset+5)) := by
        cases measured <;> exact StackPush.register rfl rfl rfl
      obtain ⟨n,u,ran,st,next,value,abi,kept,memory,endAt⟩ := affineBinary rows site image key v rc ep call machine valid fp src
        entered (by omega) (toT.trans path) pre inside frame ip left right dest hx hy trivial (ip ▸ atA) checked
      exact ⟨n,u,⟨path.trans ran,by simpa only [next,Nat.add_assoc] using endAt⟩,ran,st,next,value,abi,kept,memory⟩
  have initialTrack : track 0 t := ⟨(advances_zero _ _ _).mpr rfl,by simpa only [Nat.add_zero,parsed.rip] using nestedEntry base⟩
  obtain ⟨n,u,⟨_,atU⟩,ran,eq⟩ := arithmetic_execute_tracked pre parsed walk initialTrack
  exact ⟨n,u,ran,eq,by simpa only [eq.rip,Nat.zero_add] using atU⟩

end ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
