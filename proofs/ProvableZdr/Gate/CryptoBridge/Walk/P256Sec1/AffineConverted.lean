import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.ConversionArguments
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.AffineChoice
import P256.Proofs.Sec1.Affine.Uncompressed.Parse.Converted

namespace ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open Prelude P256.Spec P256.Spec.Program P256.Spec.Program.Routines P256.Proofs.Program
open P256.Proofs.Sec1 P256.Proofs.Sec1.Affine P256.Proofs.Sec1.Affine.Uncompressed.Parse
open P256.Proofs.Sec1.Affine.Uncompressed.Parse.Blocks P256.Proofs.SecretKeyFromBytes.Scalar
attribute [local instance] bodyBindings

private theorem choiceArgument [Bindings] {s c : RamState} {boundary : ReturnBoundary} {bytes : ByteArray}
    (y : Bool) (pre : AffineDecodePre s boundary bytes) (frame : Frame s c)
    (ip : c.RIP = if y then 0x110730 else 0x110901) :
    ∃ b, Advances boundary 1 c b ∧ Frame s b ∧ b.RIP = (if y then 0x110734 else 0x110905) ∧
      ((if y then yChoiceArgumentEffect else xChoiceArgumentEffect) c).Holds c b := by
  cases y
  · obtain ⟨b,one,rd,_,held⟩ := x_choice_argument_correct_exact _ pre.outerBoundary c
      (readyToStep frame.machine frame.bindingsSupported)
      (programText_slice (programLoaded_codeIn frame.loaded) 0x10901 xChoiceArgumentBytes (by decide) (by decide +kernel)) ip
    exact ⟨b,one,frame.after_registers rd held.agrees
      (by simp [xChoiceArgumentEffect,Effect.components,Component.Covers]) (by simp [xChoiceArgumentEffect,Effect.components]),
      held.rip,held⟩
  · obtain ⟨b,one,rd,_,held⟩ := y_choice_argument_correct_exact _ pre.outerBoundary c
      (readyToStep frame.machine frame.bindingsSupported)
      (programText_slice (programLoaded_codeIn frame.loaded) 0x10730 yChoiceArgumentBytes (by decide) (by decide +kernel)) ip
    exact ⟨b,one,frame.after_registers rd held.agrees
      (by simp [yChoiceArgumentEffect,Effect.components,Component.Covers]) (by simp [yChoiceArgumentEffect,Effect.components]),
      held.rip,held⟩

/-- Convert a parsed coordinate to Montgomery form and recover its canonical
range flag through the machine's two function calls. -/
theorem affineConverted (multiply : CoordinateMontgomeryRows) {h e ret state initial f g n m first j s t bytes x live}
    {w : Wrapper} {args : (operation w).1} (image : (operation w).2.image = .p256)
    (key : (operation w).2.image ≠ .aesGcm) (v : EntryView e.after initial) (rc : Reached installed h e.before)
    (ep : Endpoint installed h e.before state) (call : CryptoCall (operation w).2.image e ret)
    (machine : MachineReady initial) (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (entered : Advances (returnBoundary initial) first initial s) (past : first ≤ j)
    (toT : Advances (returnBoundary initial) j initial t) (pre : AffineDecodePre s (returnBoundary initial) bytes)
    (inside : ∀ a, (Stack.region s 3360).Contains a → outerFrame w e a) (frame : Frame s t)
    (y : Bool) (ip : t.RIP = if y then 0x110704 else 0x1108d8)
    (raw : Nat256At t (stackPtr s-592) x)
    (range : (if y then t.regValue .r14 else t.regValue .rbp) = (if x < Operations.domain.p then 1 else 0))
    (base : BodyAt w key v j (if y then 0x110704 else 0x1108d8) live) :
    let pc : BitVec 64 := if y then 0x110739 else 0x11090a
    ∃ count u, Advances (returnBoundary initial) count t u ∧ Frame s u ∧ u.RIP = pc ∧
      ConvertedAt y s t u x ∧ BodyAt w key v (j+count) pc (fun _ => False) := by
  intro pc
  obtain ⟨a,setup,frameA,ipA,si,di,dx,cx,r8,mem,ea,pA⟩ :=
    affineConversionArguments y image key v rc ep call machine valid fp src pre toT frame ip base
  have rawA : Nat256At a (stackPtr s-592) x := ⟨raw.1,fun i hi => by rw [mem]; exact raw.2 i hi⟩
  obtain ⟨n,c,converted,frameC,ipC,value,abi,kept,_,pC⟩ :=
    affineConversionCall multiply image key v rc ep call machine valid fp src entered (by omega)
      (toT.trans setup) pre inside frameA y ipA si di rawA dx cx r8 pA
  have reg : RegisterEffect.Registered table (if y then 0x110730 else 0x110901)
      (if y then 0x110734 else 0x110905) .keep := by cases y <;> check_register_row
  have pB := pC.step key v rc ep call machine valid fp src (action := .keep) (after := fun _ => False)
    (forWrapper image (fun tbl => RegisterEffect.Registered tbl _ _ .keep) reg) (fun _ h => h)
  obtain ⟨b,one,frameB,ipB,eb⟩ := choiceArgument y pre frameC ipC
  obtain ⟨u,six,frameU,ipU,flag,gu,pU⟩ :=
    affineChoiceCall image key v rc ep call machine valid fp src entered (by omega) (((toT.trans setup).trans converted).trans one)
      pre inside frameB y ipB pB
  have post : ConvertedAt y s t u x := by
    cases y
    · exact x_converted_result frame range ea value abi kept eb flag gu
    · exact y_converted_result range ea value abi kept eb flag gu
  exact ⟨_,u,((setup.trans converted).trans one).trans six,frameU,ipU,post,by
    simpa only [Nat.add_assoc] using pU⟩

end ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
