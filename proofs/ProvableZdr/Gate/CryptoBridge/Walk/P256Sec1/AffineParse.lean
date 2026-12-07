import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.AffineCanonical
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.AffineConverted
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.AffineSelected
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.AffineFieldCall
import P256.Proofs.Sec1.Affine.Uncompressed.Parse

namespace ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open Prelude P256.Spec P256.Proofs.Program P256.Proofs.Sec1 P256.Proofs.Sec1.Affine
open P256.Proofs.Sec1.Affine.Uncompressed P256.Proofs.Sec1.Affine.Uncompressed.Parse
attribute [local instance] bodyBindings

section
variable (multiply : CoordinateMontgomeryRows) (select : FieldSelectRows)
variable {h e ret state initial f g n m first s bytes} {w : Wrapper} {args : (operation w).1}
    (image : (operation w).2.image = .p256) (key : (operation w).2.image ≠ .aesGcm)
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (entered : Advances (returnBoundary initial) first initial s) (pre : AffineDecodePre s (returnBoundary initial) bytes)
    (read : v.Covers (registerRegion s .rsi 65)) (inside : ∀ a, (Stack.region s 3360).Contains a → outerFrame w e a)

include multiply select image key v rc ep call machine valid fp src entered pre read inside in
private theorem parseCoordinate (y : Bool) {j t live}
    (past : first ≤ j) (toT : Advances (returnBoundary initial) j initial t) (frame : Frame s t)
    (size : bytes.size = 65) (rip : t.RIP = if y then 0x110635 else 0x110820)
    (input : (if y then t.regValue .rsi else t.regValue .rbp) = s.regValue .rsi)
    (constants : y = false → t.regValue .r15 = 0xffffffff00000001 ∧ t.regValue .r12 = 0xffffffff ∧ t.regValue .r13 = 0)
    (base : BodyAt w key v j (if y then 0x110635 else 0x110820) live) :
    let value := if y then yCoordinate bytes else xCoordinate bytes
    let resume : BitVec 64 := if y then 0x110820 else 0x1109fa
    ∃ n u, Advances (returnBoundary initial) n t u ∧ Frame s u ∧ u.RIP = resume ∧
      BodyAt w key v (j+n) resume (fun _ => False) ∧
      ∃ c d a, (y = true → c.regValue .r15 = 0xffffffff00000001 ∧ c.regValue .r12 = 0xffffffff ∧ c.regValue .r13 = 0) ∧
        AgreesExcept (coordinateComponents y t) t c ∧ ConvertedAt y s c d value ∧ SelectedAt y s d a value ∧ FinishedAt y s a u value := by
  intro value resume
  obtain ⟨c,test,fc,ic,raw,flag,init,gc,atC⟩ := affineCanonical y image key v rc ep call machine valid fp src
    entered pre read inside past toT frame size rip input constants base
  have eq : Standards.SECG.ECC.Encoding.octetsToNat
      (bytes.extract (if y then 33 else 1) (if y then 65 else 33)) = value := by cases y <;> rfl
  rw [eq] at raw flag
  have toC := toT.trans test
  obtain ⟨nd,d,convert,fd,id,converted,atD⟩ := affineConverted multiply image key v rc ep call machine valid fp src
    entered (by omega) toC pre inside fc y ic raw flag atC
  have toD := toC.trans convert
  obtain ⟨na,a,choose,fa,ia,selected,atA⟩ := affineSelected y image key v rc ep call machine valid fp src
    entered (by omega) toD pre inside fd id converted.1 converted.2.1 (by
      intro hy
      simpa only [hy,Bool.false_eq_true,ite_false] using converted.2.2.2.2.1) atD
  obtain ⟨nu,u,finish,fu,iu,finished,atU⟩ := affineField select y image key v rc ep call machine valid fp src
    entered (by omega) (toD.trans choose) pre inside fa ia selected.1 selected.2.1 atA
  exact ⟨_,u,((test.trans convert).trans choose).trans finish,fu,iu,by
    simpa only [Nat.add_assoc] using atU,c,d,a,init,gc,converted,selected,finished⟩

set_option maxHeartbeats 3000000 in
include multiply select image key v rc ep call machine valid fp src entered pre read inside in
/-- Parse the two big-endian coordinate strings, check their canonical ranges
and preserve both Montgomery values at the entry to the curve equation. -/
theorem affineParse {j t live} (past : first ≤ j) (toT : Advances (returnBoundary initial) j initial t)
    (routed : Routed s t 4) (size : bytes.size = 65) (rip : t.RIP = 0x110635)
    (base : BodyAt w key v j 0x110635 live) :
    ∃ n u, Advances (returnBoundary initial) n t u ∧ Parsed s u bytes ∧
      BodyAt w key v (j+n) 0x1109fa (fun _ => False) := by
  obtain ⟨ny,y,yr,fy,iy,atY,c,d,a,constants,cy,dy,ay,uy⟩ :=
    parseCoordinate multiply select image key v rc ep call machine valid fp src entered pre read inside true past toT
      routed.toFrameState size rip routed.input (by intro h; cases h) base
  have parsedY := parsedY_of_stages routed (constants rfl) cy dy ay uy fy iy
  obtain ⟨nx,u,xr,fu,iu,atU,cx,dx,ax,_,gc,gd,ga,gu⟩ :=
    parseCoordinate multiply select image key v rc ep call machine valid fp src entered pre read inside false (by omega)
      (toT.trans yr) fy size iy parsedY.input (fun _ => ⟨parsedY.r15,parsedY.r12,parsedY.r13⟩) atY
  exact ⟨_,u,yr.trans xr,parsed_of_x_stages parsedY gc gd ga gu fu iu,by
    change BodyAt w key v ((j+ny)+nx) 0x1109fa (fun _ => False) at atU
    simpa only [Nat.add_assoc] using atU⟩

end
end ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
