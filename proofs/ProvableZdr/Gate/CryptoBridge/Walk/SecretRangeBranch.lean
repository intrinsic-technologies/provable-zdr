import P256.Proofs.SecretKeyFromBytes.Scalar.Finish.Branch
import ProvableZdr.Gate.CryptoBridge.Walk.SecretCompared
import ProvableZdr.Gate.CryptoBridge.Walk.SecretChoice

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Spec P256.Proofs.SecretKeyFromBytes.Scalar
attribute [local instance] bodyBindings

/-- After the first Choice return, CMP/JNE selects the reject epilogue or
the zero test. The four loaded scalar limbs survive both paths. -/
theorem secret_range_branch {h e ret state initial input}
    (v : EntryView e.after initial) (rc : Reached installed h e.before)
    (ep : Endpoint installed h e.before state) (call : CryptoCall .p256 e ret)
    (entry : e.after.RIP.toNat = secretOp.entry) (machine : MachineReady initial)
    (valid : secretOp.valid initial input) (obs : secretOp.observed e.after input) (fp : Footprint v .p256) :
    ∃ b, Advances (returnBoundary initial) 314 initial b ∧ Finish.Stage initial b ∧
      b.RIP = (if Arith.uint input < Operations.domain.n then 0x101ba9 else 0x101c08) ∧
      SecretAt v 314 (if Arith.uint input < Operations.domain.n then 0x101ba9 else 0x101c08) ∧
      b.regValue .r15 = BitVec.ofNat 64 (Arith.uint input) ∧
      b.regValue .r12 = BitVec.ofNat 64 (Arith.uint input/2^64) ∧
      b.regValue .r13 = BitVec.ofNat 64 (Arith.uint input/2^128) ∧
      b.regValue .rbp = BitVec.ofNat 64 (Arith.uint input/2^192) := by
  have key : (operation .secretKey).2.image ≠ .aesGcm := by decide
  obtain ⟨_, _, run⟩ := Proof.Crypto.secretKeyFromBytes.1 initial input machine valid
  obtain ⟨_, _, src⟩ := keyCursorAtCall .secretKey input key v rc ep call machine valid fp run
  obtain ⟨t,path,stateT,compared⟩ := secret_compared v rc ep call entry machine valid obs fp
  obtain ⟨a,choice,ast,arip,aax,af,atChoice⟩ := secret_choice_call v rc ep call machine valid fp src
    0x1ba0 0x174cb (by decide) (by decide +kernel) (by decide +kernel) (StackPush.register rfl rfl rfl)
    compared path stateT.toStage stateT.rip
  have ax : a.regValue .rax = if decide (Arith.uint input < Operations.domain.n) then 1 else 0 := by
    rw [aax]
    change ((t.regValue .rdi).setWidth 8).setWidth 64 = _
    rw [stateT.valid]
    split <;> simp_all
  obtain ⟨b,branch,bst,brip,bf⟩ := Finish.range_branch_exact valid machine.1 machine.2 ast arip ax
  have pathB := (path.trans choice).trans branch
  have atCmp : SecretAt v 312 0x101ba5 := atChoice
  have atJump : SecretAt v 313 0x101ba7 := atCmp.step key v rc ep call machine valid fp src
    (action := .write (fun _ => True)) (by check_register_row) (fun _ _ => trivial)
  simp only [decide_eq_true_eq] at brip
  refine ⟨b,pathB,bst,brip,?_,?_,?_,?_,?_⟩
  · exact atJump.guardTo key v rc ep call machine valid fp src (op := .branch (.conditional 5) 2 0x5f)
      (GuardOp.register rfl ⟨by decide,by decide⟩ rfl rfl) ⟨b,pathB,brip⟩
  · exact (bf.read (n:=64) (r:=15) (by simp)).trans
      ((af.read (n:=64) (r:=15) (by simp [Finish.choiceClobbers])).trans stateT.limb0)
  · exact (bf.read (n:=64) (r:=12) (by simp)).trans
      ((af.read (n:=64) (r:=12) (by simp [Finish.choiceClobbers])).trans stateT.limb1)
  · exact (bf.read (n:=64) (r:=13) (by simp)).trans
      ((af.read (n:=64) (r:=13) (by simp [Finish.choiceClobbers])).trans stateT.limb2)
  · exact (bf.read (n:=64) (r:=5) (by simp)).trans
      ((af.read (n:=64) (r:=5) (by simp [Finish.choiceClobbers])).trans stateT.limb3)

end ProvableZdr.Gate.CryptoBridge.P256Body
