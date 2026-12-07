import ProvableZdr.Gate.CryptoBridge.Walk.PublicEquality
import P256.Proofs.PublicKeyWrapper.Compute.Tag.ZeroCheck
import P256.Proofs.PublicKeyWrapper.Compute.Tag.ZeroBranch

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Spec P256.Proofs.Program P256.Proofs.PublicKeyWrapper P256.Proofs.SecretKeyFromBytes.Scalar
attribute [local instance] bodyBindings

/-- Pass the public wrapper's nonzero-scalar check and retain the four
scalar limbs for the following public-point computation. -/
theorem publicScalar {h e ret state initial input f g n m}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall .p256 e ret) (entry : e.after.RIP.toNat = publicOp.entry) (machine : MachineReady initial)
    (valid : publicOp.valid initial input) (obs : publicOp.observed e.after input) (fp : Footprint v .p256)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after) :
    ∃ u, Advances (returnBoundary initial) 383 initial u ∧ State initial u 344 ∧
      u.RIP = 0x101f60 ∧ Nat256At u (stackPtr initial-272) (Arith.uint input) ∧ PublicAt v 383 0x101f60 := by
  have key : (operation .publicKey).2.image ≠ .aesGcm := by decide
  obtain ⟨t,u,prep,path,stage,ip,value,frame,base⟩ := publicEqualCall v rc ep call entry machine valid obs fp src
  have raw := valid.choose_spec
  have outside := outer_boundary raw machine.2 machine.1
  have positive := ((arguments_iff input).mp raw.argumentsValid).2.1
  obtain ⟨z,⟨b,c,two,stB,ipB,push,sp,word,marks,six⟩,eight,stZ,ipZ,zero,scalar⟩ :=
    Compute.Tag.after_equal raw outside prep positive stage ip value frame
  have mask : PublicAt v 374 0x101f50 := base.step key v rc ep call machine valid fp src
    (action := .write GuardOp.live) (by check_register_row) (fun _ h => h)
  have arg : PublicAt v 375 0x101f53 := mask.step key v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  have choice : PublicAt v 381 0x101f58 := choiceRows (w := .publicKey) rfl v rc ep call machine valid fp src
    (depth := 344) (pc := 0x101f53) (StackPush.register rfl rfl rfl)
    (fun a ha hp => call_stack_avoids raw a ha (.inr hp)) (by decide) (by decide) (by decide)
    arg (path.trans two) ipB stB.rsp push sp word marks six ipZ stZ.rsp
  have status : (Operand.reg 0 : Operand 8).read z = 0 := by
    change (z.regValue .rax).setWidth 8 = _
    rw [zero]
    rfl
  obtain ⟨d,run,ready,ipD,ag⟩ := Compute.Tag.zero_branch
    (readyToStep stZ.machine stZ.bindingsSupported) stZ.loaded ipZ status outside
  have test : PublicAt v 382 0x101f5a := choice.step key v rc ep call machine valid fp src
    (action := .write GuardOp.live) (by check_register_row) (fun _ h => h)
  have whole := (path.trans eight).trans run
  have done : PublicAt v 383 0x101f60 := test.guardTo key v rc ep call machine valid fp src
    (op := .branch (.conditional 5) 6 0x12f) (GuardOp.register rfl ⟨by decide,by decide⟩ rfl rfl) ⟨d,whole,ipD⟩
  have stateD := stZ.after_effect raw run ready ag (by simp [WritesWithin,Component.Covers])
    ((ag.read (n:=64) (r:=4) (by simp)).trans stZ.rsp) (by simp) (by simp)
  have memory := ag.external (by simp [Component.Covers])
  exact ⟨d,whole,stateD,ipD,⟨scalar.1,fun i hi => by rw [memory]; exact scalar.2 i hi⟩,done⟩

end ProvableZdr.Gate.CryptoBridge.P256Body
