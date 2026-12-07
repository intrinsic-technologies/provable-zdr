import P256.Proofs.SecretKeyFromBytes.Scalar.Finish.ZeroCheck.Equality
import ProvableZdr.Gate.CryptoBridge.Walk.SecretEqualLimb
import ProvableZdr.Gate.CryptoBridge.Walk.SecretPrepared
import ProvableZdr.Gate.CryptoBridge.Walk.EqualEnds

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Spec P256.Proofs.Program P256.Proofs.SecretKeyFromBytes.Scalar
attribute [local instance] bodyBindings

/-- Reach the return from the four-limb equality test with its actual byte
result and original caller register frame. -/
theorem secret_equal_call {h e ret state initial input}
    (v : EntryView e.after initial) (rc : Reached installed h e.before)
    (ep : Endpoint installed h e.before state) (call : CryptoCall .p256 e ret)
    (entry : e.after.RIP.toNat = secretOp.entry) (machine : MachineReady initial)
    (valid : secretOp.valid initial input) (obs : secretOp.observed e.after input) (fp : Footprint v .p256)
    (range : Arith.uint input < Operations.domain.n) :
    ∃ t u, Finish.PreparedState initial t (Arith.uint input) ∧ Advances (returnBoundary initial) 373 initial u ∧
      Finish.Stage initial u ∧ u.RIP = 0x101bfa ∧ (u.regValue .rax).setWidth 8 = (if Arith.uint input = 0 then 1 else 0) ∧
      AgreesExcept ([.mem (stackPtr initial-224) 8,.reg 4] ++ Equal.clobbers) t u ∧ SecretAt v 373 0x101bfa := by
  have key : (operation .secretKey).2.image ≠ .aesGcm := by decide
  obtain ⟨_,_,run⟩ := Proof.Crypto.secretKeyFromBytes.1 initial input machine valid
  obtain ⟨_,_,src⟩ := keyCursorAtCall .secretKey input key v rc ep call machine valid fp run
  obtain ⟨t,path,st,base⟩ := secret_prepared v rc ep call entry machine valid obs fp range
  obtain ⟨u,⟨c,one,pre,sp,top,di,dx⟩,fortySeven,post,ip,al,frame⟩ := Finish.equal_call_exact valid machine.1 machine.2 st
  have located : StackPush.Located table _ _ _ _ _ _ 326 GuardOp.live 0x101bf5 216 :=
    ⟨base.paired,fun here => by
      have eq := RunResult.outOfFuel.inj (Option.some.inj (here.rawAdvances.1.symm.trans path))
      rw [eq]
      exact ⟨st.rip,st.rsp⟩⟩
  have pushed := located.push key v rc ep call machine valid fp src (target := 0x119270) (value := .imm 0x101bfa)
    (StackPush.register rfl rfl rfl) (fun a hit inTable => call_stack_avoids valid.choose_spec a hit (.inr inTable))
    (by decide) (by decide)
  have start : SecretAt v 327 0x119270 := ⟨pushed.paired,fun here => (pushed.position here).1⟩
  obtain ⟨a,first,head,atHead⟩ := equalStartRows (w := .secretKey) rfl v rc ep call machine valid fp src start (path.trans one) pre
  have atA := (path.trans one).trans first
  obtain ⟨b,r0,s0,d0⟩ := secret_equal_limb v rc ep call machine valid fp src atHead atA pre head sp di dx (by decide)
  obtain ⟨d,r1,s1,d1⟩ := secret_equal_limb v rc ep call machine valid fp src d0 (atA.trans r0) pre s0 sp di dx (by decide)
  obtain ⟨e1,r2,s2,d2⟩ := secret_equal_limb v rc ep call machine valid fp src d1 ((atA.trans r0).trans r1) pre s1 sp di dx (by decide)
  obtain ⟨z,r3,s3,d3⟩ := secret_equal_limb v rc ep call machine valid fp src d2 (((atA.trans r0).trans r1).trans r2) pre s2 sp di dx (by decide)
  have returned := equalFinishRows (w := .secretKey) (depth := 216) rfl v rc ep call machine valid fp src d3 ((((atA.trans r0).trans r1).trans r2).trans r3) pre s3 sp top (by decide) (by decide)
  exact ⟨t,u,st,path.trans fortySeven,post,ip,al,frame,returned⟩

end ProvableZdr.Gate.CryptoBridge.P256Body
