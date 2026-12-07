import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.AffineLimbCall
import P256.Proofs.Sec1.Affine.Uncompressed.Parse.Selected

namespace ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open Prelude P256.Spec P256.Spec.Program P256.Spec.Program.Routines P256.Proofs.Program
open P256.Proofs.Sec1 P256.Proofs.Sec1.Affine P256.Proofs.Sec1.Affine.Uncompressed.Parse P256.Proofs.Field
open P256.Proofs.Program.ScalarFrame (workRegion)
attribute [local instance] bodyBindings

/-- Select the converted coordinate or zero according to the canonicality test.
The raw postcondition retains the other coordinate and its saved validity bit. -/
theorem affineSelected (y : Bool) {h e ret state initial f g n m first j s t bytes x live}
    {w : Wrapper} {args : (operation w).1} (image : (operation w).2.image = .p256)
    (key : (operation w).2.image ≠ .aesGcm) (v : EntryView e.after initial) (rc : Reached installed h e.before)
    (ep : Endpoint installed h e.before state) (call : CryptoCall (operation w).2.image e ret)
    (machine : MachineReady initial) (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (entered : Advances (returnBoundary initial) first initial s) (past : first ≤ j)
    (toT : Advances (returnBoundary initial) j initial t) (pre : AffineDecodePre s (returnBoundary initial) bytes)
    (inside : ∀ a, (Stack.region s 3360).Contains a → outerFrame w e a) (frame : Frame s t)
    (rip : t.RIP = if y then 0x110739 else 0x11090a)
    (flag : t.regValue .rax = if x < Operations.domain.p then 1 else 0)
    (value : MontgomeryAt t (stackPtr s-744) (x % Operations.domain.p))
    (pointer : y = false → t.regValue .r12 = stackPtr s-744)
    (base : BodyAt w key v j (if y then 0x110739 else 0x11090a) live) :
    let resume : BitVec 64 := if y then 0x110790 else 0x11095f
    ∃ count u, Advances (returnBoundary initial) count t u ∧ Frame s u ∧ u.RIP = resume ∧
      SelectedAt y s t u x ∧ BodyAt w key v (j+count) resume (fun _ => False) := by
  intro resume
  obtain ⟨z,a,five,ez,fz,six,ea,fa,atA⟩ :=
    affineZeroArguments y image key v rc ep call machine valid fp src entered past pre inside toT frame rip base
  have arguments : LimbArguments y s a x := by
    cases y
    · exact x_select_operands pre frame fz flag value (pointer rfl) ez ea
    · exact y_select_operands pre frame fz flag value ez ea
  have ipA : a.RIP = if y then 0x11078b else 0x11095a := by cases y <;> exact ea.rip
  have zero : MontgomeryAt a (a.regValue .rdi) 0 := by rw [arguments.dest]; exact arguments.zero
  have toA := toT.trans (five.trans six)
  obtain ⟨n,u,run,frameU,ipU,raw,abi,kept,_,endAt⟩ := affineLimbCall y image key v rc ep call machine valid fp src
    entered (by omega) toA pre inside fa ipA arguments.counts arguments.source arguments.dest zero arguments.value arguments.choice atA
  have result : SelectedAt y s t u x := by
    cases y
    · exact x_selected_result frame ez ea arguments raw abi kept
    · exact y_selected_result frame ez ea arguments raw abi kept
  exact ⟨_,u,(five.trans six).trans run,frameU,ipU,result,by simpa only [Nat.add_assoc] using endAt⟩

end ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
