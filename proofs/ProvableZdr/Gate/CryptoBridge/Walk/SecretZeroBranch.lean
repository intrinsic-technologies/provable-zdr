import P256.Proofs.SecretKeyFromBytes.Scalar.Finish.ZeroCheck
import P256.Proofs.SecretKeyFromBytes.Scalar.Finish.Branch
import ProvableZdr.Gate.CryptoBridge.Walk.SecretEquality
import ProvableZdr.Gate.CryptoBridge.Walk.SecretRangeReject

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Spec P256.Proofs.SecretKeyFromBytes.Scalar
attribute [local instance] bodyBindings

/-- The second Choice call, TEST and conditional branch select zero rejection
or successful serialization while retaining all four decoded limbs. -/
theorem secret_zero_branch {h e ret state initial input}
    (v : EntryView e.after initial) (rc : Reached installed h e.before)
    (ep : Endpoint installed h e.before state) (call : CryptoCall .p256 e ret)
    (entry : e.after.RIP.toNat = secretOp.entry) (machine : MachineReady initial)
    (valid : secretOp.valid initial input) (obs : secretOp.observed e.after input) (fp : Footprint v .p256)
    (range : Arith.uint input < Operations.domain.n) :
    ∃ t, Advances (returnBoundary initial) 383 initial t ∧ Finish.Stage initial t ∧
      t.RIP = (if Arith.uint input = 0 then 0x101c08 else 0x101c1f) ∧
      SecretAt v 383 (if Arith.uint input = 0 then 0x101c08 else 0x101c1f) ∧
      t.regValue .r15 = BitVec.ofNat 64 (Arith.uint input) ∧
      t.regValue .r12 = BitVec.ofNat 64 (Arith.uint input/2^64) ∧
      t.regValue .r13 = BitVec.ofNat 64 (Arith.uint input/2^128) ∧
      t.regValue .rbp = BitVec.ofNat 64 (Arith.uint input/2^192) := by
  have key : (operation .secretKey).2.image ≠ .aesGcm := by decide
  obtain ⟨_,_,run⟩ := Proof.Crypto.secretKeyFromBytes.1 initial input machine valid
  obtain ⟨_,_,src⟩ := keyCursorAtCall .secretKey input key v rc ep call machine valid fp run
  obtain ⟨t,u,prep,path,stage,ip,value,frame,base⟩ := secret_equal_call v rc ep call entry machine valid obs fp range
  obtain ⟨z,⟨b,two,stB,ipB⟩,eight,checked⟩ := Finish.check_after_equal valid machine.1 machine.2 prep stage ip value frame
  have mask : SecretAt v 374 0x101bfc := base.step key v rc ep call machine valid fp src
    (action := .write GuardOp.live) (by check_register_row) (fun _ h => h)
  have choice : SecretAt v 375 0x101bff := mask.step key v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  obtain ⟨_,_,_,_,_,_,retChoice⟩ := secret_choice_call v rc ep call machine valid fp src
    0x1bff 0x1746c (by decide) (by decide +kernel) (by decide +kernel) (StackPush.register rfl rfl rfl)
    choice (path.trans two) stB ipB
  have atTest : SecretAt v 381 0x101c04 := retChoice
  have test : SecretAt v 382 0x101c06 := atTest.step key v rc ep call machine valid fp src
    (action := .write GuardOp.live) (by check_register_row) (fun _ h => h)
  obtain ⟨s,branch,post,brip,bf⟩ := Finish.zero_branch_exact valid machine.1 machine.2 checked.toStage checked.rip
    (zero := decide (Arith.uint input = 0)) (by simpa only [decide_eq_true_eq] using checked.zero)
  have after := (path.trans eight).trans branch
  simp only [decide_eq_true_eq] at brip
  exact ⟨s,after,post,brip,test.guardTo key v rc ep call machine valid fp src
    (op := .branch (.conditional 4) 2 0x17) (GuardOp.register rfl ⟨by decide,by decide⟩ rfl rfl) ⟨s,after,brip⟩,
    (bf.read (n:=64) (r:=15) (by simp)).trans checked.limb0,
    (bf.read (n:=64) (r:=12) (by simp)).trans checked.limb1,
    (bf.read (n:=64) (r:=13) (by simp)).trans checked.limb2,
    (bf.read (n:=64) (r:=5) (by simp)).trans checked.limb3⟩

/-- The zero-scalar rejection path reaches its first caller return after 392 owned steps. -/
theorem secret_zero_return {h e ret state initial input}
    (v : EntryView e.after initial) (rc : Reached installed h e.before)
    (ep : Endpoint installed h e.before state) (call : CryptoCall .p256 e ret)
    (entry : e.after.RIP.toNat = secretOp.entry) (machine : MachineReady initial)
    (valid : secretOp.valid initial input) (obs : secretOp.observed e.after input) (fp : Footprint v .p256)
    (zero : Arith.uint input = 0) : SecretReturned v 392 := by
  have key : (operation .secretKey).2.image ≠ .aesGcm := by decide
  obtain ⟨_,_,run⟩ := Proof.Crypto.secretKeyFromBytes.1 initial input machine valid
  obtain ⟨_,_,src⟩ := keyCursorAtCall .secretKey input key v rc ep call machine valid fp run
  have range : Arith.uint input < Operations.domain.n := zero ▸ (by decide +kernel)
  obtain ⟨t,path,stage,ip,base,_⟩ := secret_zero_branch v rc ep call entry machine valid obs fp range
  simp only [zero,ite_true] at ip base
  exact secret_reject v rc ep call machine valid fp src base path
    (P256.Proofs.SecretKeyWrapper.Epilogue.State.of_inline stage.toInlineState) ip

end ProvableZdr.Gate.CryptoBridge.P256Body
