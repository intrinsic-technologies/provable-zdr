import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Providers.PointAdd.Subtract.Body
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Providers.DirectJump
import P256.Proofs.Field.Jump

namespace ProvableZdr.Gate.CryptoBridge.P256Body.PointAdd
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.Program P256.Proofs.Field
attribute [local instance] bodyBindings

/-- Public subtraction dispatches to the 94-step body without disturbing its arguments. -/
theorem fieldSubtractRowsExact : FieldSubtractExact 0x1137e0 95 := by
  intro x y w image args h e ret state initial f g n m tick s v
  intro rc ep call machine valid fp src path base pre left right leftRead rightRead contained
  obtain ⟨d,one,ready,fx⟩ :=
    (jmp_rel32_effect_step 0x1137e0 1851 (by decide +kernel)).advances
      (readyToStep pre.machine pre.bindingsSupported)
      (programText_slice (programLoaded_codeIn pre.loaded) 0x137e0 _ (by decide) (by decide +kernel)) pre.rip
      (boundary_ne_program pre.outerBoundary (inProgram_of_textOffset 0x13f20 (by decide)))
  have ag : AgreesExcept [.rip] s d := fx.agrees
  have next := pre.after_rip ready ag fx.rip
  have atBody : P256At image v (tick+1) 0x113f20 (fun _ => False) :=
    EcdhProvider.jump image v rc ep call machine valid fp src (pc := 0x1137e0) (disp := 1851)
      (GuardOp.register rfl ⟨by decide,by decide⟩ rfl rfl) base
  have mem := ag.external (by simp [Component.Covers])
  have si : d.regValue .rsi = s.regValue .rsi := ag.read (n := 64) (r := 6) (by simp)
  have dx : d.regValue .rdx = s.regValue .rdx := ag.read (n := 64) (r := 2) (by simp)
  have di : d.regValue .rdi = s.regValue .rdi := ag.read (n := 64) (r := 7) (by simp)
  have sp : d.regValue .rsp = s.regValue .rsp := ag.read (n := 64) (r := 4) (by simp)
  have lp : MontgomeryAt d (d.regValue .rsi) x := by
    simpa only [MontgomeryAt,P256.Proofs.SecretKeyFromBytes.Scalar.Nat256At,mem,si] using left
  have rp : MontgomeryAt d (d.regValue .rdx) y := by
    simpa only [MontgomeryAt,P256.Proofs.SecretKeyFromBytes.Scalar.Nat256At,mem,dx] using right
  obtain ⟨t,steps,result,value,finished⟩ := fieldSubtractBodyRowsExact x y w image args v
    rc ep call machine valid fp src (path.trans one) atBody next lp rp
    (by simpa only [registerRegion,si] using leftRead)
    (by simpa only [registerRegion,dx] using rightRead)
    (by
      intro a h
      apply contained
      simpa only [registerRegion,Stack.region,sp,di] using h)
  have word : (returnBoundary d).rip = (returnBoundary s).rip := by
    change memLoad d.external (stackPtr d) 64 = memLoad s.external (stackPtr s) 64
    rw [mem,show stackPtr d = stackPtr s from sp]
  exact ⟨t,one.trans steps,result_prepend_rip result one ag,di ▸ value,by
    simpa only [word] using finished⟩

theorem fieldSubtractRows : FieldSubtractRowsAt 0x1137e0 := fieldSubtractRowsExact.rows

/-- Point addition states subtraction using the curve definition with reduced inputs. -/
theorem fieldSubRows : Sec1.BinaryFieldRows 0x1137e0 24 (fun _ => True)
    (Standards.SECG.ECC.Curve.fieldSub P256.Spec.Operations.domain.p) := by
  intro x y w image args h e ret state initial f g n m tick s v key table inside b atRow
  intro rc ep call machine valid fp src path start pre reads contained
  obtain ⟨uCount,u,steps,result,value,finished⟩ := fieldSubtractRows x y w image args v
    rc ep call machine valid fp src path start pre reads contained
  refine ⟨uCount,u,steps,result,?_,finished⟩
  simpa only [Standards.SECG.ECC.Curve.fieldSub,Nat.mod_eq_of_lt pre.2.2.1.1,
    Nat.mod_eq_of_lt pre.2.2.2.1] using value

end ProvableZdr.Gate.CryptoBridge.P256Body.PointAdd
