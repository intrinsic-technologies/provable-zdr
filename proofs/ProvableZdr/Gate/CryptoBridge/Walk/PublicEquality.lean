import ProvableZdr.Gate.CryptoBridge.Walk.EqualEnds
import ProvableZdr.Gate.CryptoBridge.Walk.PublicPrepared
import P256.Proofs.PublicKeyWrapper.Compute.Tag.Equality

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Spec P256.Proofs.Program P256.Proofs.PublicKeyWrapper P256.Proofs.SecretKeyFromBytes.Scalar
attribute [local instance] bodyBindings

/-- The four-limb comparison reads both stack buffers and returns the
equality byte to the public-key wrapper after its 47th owned instruction. -/
theorem publicEqualCall {h e ret state initial input f g n m}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall .p256 e ret) (entry : e.after.RIP.toNat = publicOp.entry) (machine : MachineReady initial)
    (valid : publicOp.valid initial input) (obs : publicOp.observed e.after input) (fp : Footprint v .p256)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after) :
    ∃ t u, Compute.Tag.PreparedState initial t (Arith.uint input) ∧ Advances (returnBoundary initial) 373 initial u ∧
      State initial u 344 ∧ u.RIP = 0x101f4e ∧ (u.regValue .rax).setWidth 8 = (if Arith.uint input = 0 then 1 else 0) ∧
      AgreesExcept ([.mem (stackPtr initial-352) 8,.reg 4] ++ Equal.clobbers) t u ∧ PublicAt v 373 0x101f4e := by
  have key : (operation .publicKey).2.image ≠ .aesGcm := by decide
  obtain ⟨t,path,st,base⟩ := publicPrepared v rc ep call entry machine valid obs fp src
  have raw := valid.choose_spec
  obtain ⟨u,⟨c,one,pre,sp,top,di,dx⟩,fortySeven,post,ip,al,frame⟩ := Compute.Tag.equal_call_exact raw
    (outer_boundary raw machine.2 machine.1) st
  have located : StackPush.Located table _ _ _ _ _ _ 326 GuardOp.live 0x101f49 344 :=
    ⟨base.paired,fun here => by
      have eq := RunResult.outOfFuel.inj (Option.some.inj (here.rawAdvances.1.symm.trans path))
      rw [eq]
      exact ⟨st.rip,st.rsp⟩⟩
  have pushed := located.push key v rc ep call machine valid fp src (target := 0x119270) (value := .imm 0x101f4e)
    (StackPush.register rfl rfl rfl) (fun a hit inTable => call_stack_avoids valid.choose_spec a hit (.inr inTable))
    (by decide) (by decide)
  have start : PublicAt v 327 0x119270 := ⟨pushed.paired,fun here => (pushed.position here).1⟩
  obtain ⟨a,first,head,atHead⟩ := equalStartRows (w := .publicKey) rfl v rc ep call machine valid fp src start (path.trans one) pre
  have atA := (path.trans one).trans first
  obtain ⟨b,r0,s0,d0⟩ := equalLimbRows (w := .publicKey) (depth := 352) (leftDepth := 272) (rightDepth := 344) rfl
    v rc ep call machine valid fp src atHead atA pre head sp di dx (by decide) (by decide) (by decide)
  obtain ⟨d,r1,s1,d1⟩ := equalLimbRows (w := .publicKey) (depth := 352) (leftDepth := 272) (rightDepth := 344) rfl
    v rc ep call machine valid fp src d0 (atA.trans r0) pre s0 sp di dx (by decide) (by decide) (by decide)
  obtain ⟨e1,r2,s2,d2⟩ := equalLimbRows (w := .publicKey) (depth := 352) (leftDepth := 272) (rightDepth := 344) rfl
    v rc ep call machine valid fp src d1 ((atA.trans r0).trans r1) pre s1 sp di dx (by decide) (by decide) (by decide)
  obtain ⟨z,r3,s3,d3⟩ := equalLimbRows (w := .publicKey) (depth := 352) (leftDepth := 272) (rightDepth := 344) rfl
    v rc ep call machine valid fp src d2 (((atA.trans r0).trans r1).trans r2) pre s2 sp di dx (by decide) (by decide) (by decide)
  have returned := equalFinishRows (w := .publicKey) (depth := 344) rfl v rc ep call machine valid fp src d3 ((((atA.trans r0).trans r1).trans r2).trans r3) pre s3 sp top (by decide) (by decide)
  exact ⟨t,u,st,path.trans fortySeven,post,ip,al,frame,returned⟩

end ProvableZdr.Gate.CryptoBridge.P256Body
