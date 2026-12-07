import ProvableZdr.Gate.CryptoBridge.Walk.FieldAdditionBody
import ProvableZdr.Gate.CryptoBridge.Walk.FieldAdditionStart

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.Program P256.Proofs.Field
attribute [local instance] bodyBindings

/-- The public addition consists of its one dispatch jump followed by the
shared body used by field doubling. -/
theorem fieldAdditionRowsExact : FieldAdditionExact 0x1137c0 78 := by
  intro x y w image args h e ret state initial f g n m tick s v
  intro rc ep call machine valid fp src path base pre left right leftRead rightRead contained
  obtain ⟨d,one,ag,next,atBody⟩ :=
    fieldAdditionDispatch image v rc ep call machine valid fp src path pre base
  have mem := ag.external (by simp [Component.Covers])
  have si : d.regValue .rsi = s.regValue .rsi := ag.read (n := 64) (r := 6) (by simp)
  have dx : d.regValue .rdx = s.regValue .rdx := ag.read (n := 64) (r := 2) (by simp)
  have di : d.regValue .rdi = s.regValue .rdi := ag.read (n := 64) (r := 7) (by simp)
  have sp : d.regValue .rsp = s.regValue .rsp := ag.read (n := 64) (r := 4) (by simp)
  have lp : MontgomeryAt d (d.regValue .rsi) x := by
    simpa only [MontgomeryAt,P256.Proofs.SecretKeyFromBytes.Scalar.Nat256At,mem,si] using left
  have rp : MontgomeryAt d (d.regValue .rdx) y := by
    simpa only [MontgomeryAt,P256.Proofs.SecretKeyFromBytes.Scalar.Nat256At,mem,dx] using right
  obtain ⟨t,steps,result,value,finished⟩ := fieldAdditionBodyRowsExact x y w image args v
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

theorem fieldAdditionRows : FieldAdditionRowsAt 0x1137c0 := fieldAdditionRowsExact.rows

end ProvableZdr.Gate.CryptoBridge.P256Body
