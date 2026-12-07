import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Providers.DirectJump
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Providers.PointAdd.DoubleResult
import ProvableZdr.Gate.CryptoBridge.Walk.FieldAdditionBody

set_option autoImplicit false
namespace ProvableZdr.Gate.CryptoBridge.P256Body.PointAdd
open Proof Proof.Crypto Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Spec P256.Proofs.Program P256.Proofs.Field
attribute [local instance] bodyBindings

abbrev FieldDoubleRows : Prop :=
  ∀ x, NestedRows 0x1137f0 32 16 (fun s => [registerRegion s .rsi 32])
    (fun s b => CalleePre s b 0x1137f0 32 32 16 ∧ MontgomeryAt s (s.regValue .rsi) x)
    (fun s u => MontgomeryAt u (s.regValue .rdi) ((x+x)%Operations.domain.p))

/-- The public doubling entry sets RDX to RSI and tail-calls the addition body. -/
theorem fieldDoubleRows : FieldDoubleRows := by
  intro x w image args h e ret state initial f g n m tick s v key table inside b atRow
  intro rc ep call machine valid fp cursor path start pre reads contained
  obtain ⟨pre,input⟩ := pre
  have move : atRow (tick+1) 0x1137f3 (fun _ => False) :=
    start.step key v rc ep call machine valid fp cursor
      (forWrapper image (fun body => RegisterEffect.Registered body 0x1137f0 0x1137f3 .keep)
        (by check_register_row)) (fun _ h => h)
  have jump : atRow (tick+2) 0x113e10 (fun _ => False) :=
    EcdhProvider.jump image v rc ep call machine valid fp cursor
      (pc := 0x1137f3) (disp := 1560) (GuardOp.register rfl ⟨by decide,by decide⟩ rfl rfl) move
  obtain ⟨d,two,child,held,equal⟩ := Double.enter pre
  have memory := held.external (by simp [Component.Covers])
  have si : d.regValue .rsi = s.regValue .rsi := held.read (n := 64) (r := 6) (by simp)
  have di : d.regValue .rdi = s.regValue .rdi := held.read (n := 64) (r := 7) (by simp)
  have sp : d.regValue .rsp = s.regValue .rsp := held.read (n := 64) (r := 4) (by simp)
  have left : MontgomeryAt d (d.regValue .rsi) x := by
    simpa only [MontgomeryAt,P256.Proofs.SecretKeyFromBytes.Scalar.Nat256At,memory,si] using input
  have covered := reads _ (List.mem_cons_self ..)
  obtain ⟨k,u,run,result,value,after⟩ := fieldAdditionBodyRows x x w image args v rc ep call machine valid fp cursor
    (path.trans two) jump ⟨child,trivial,left,by simpa only [equal] using left⟩ (by
      intro reg member
      simp only [List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl | rfl
      · simpa only [registerRegion,si] using covered
      · simpa only [registerRegion,equal,si] using covered) (by
      simpa only [registerRegion,Stack.region,di,sp] using contained)
  obtain ⟨full,outer,retEq⟩ := doubleResult two held run result
  have output : MontgomeryAt u (s.regValue .rdi) ((x+x) % Operations.domain.p) := by
    simpa only [di] using value
  exact ⟨2+k,u,full,outer,output,by simpa only [Nat.add_assoc,retEq] using after⟩

end ProvableZdr.Gate.CryptoBridge.P256Body.PointAdd
