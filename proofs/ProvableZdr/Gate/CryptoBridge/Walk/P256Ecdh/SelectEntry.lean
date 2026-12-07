import P256.Proofs.EcdhWrapper.Scalar.Selected
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.ScalarCall
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.StackBlocks

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Prelude Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Spec P256.Spec.Program P256.Spec.Program.Routines P256.Proofs.Program P256.Proofs.EcdhWrapper P256.Proofs.EcdhWrapper.Scalar
open P256.Proofs.SecretKeyFromBytes.Scalar (Nat256At)
attribute [local instance] bodyBindings

/-- From the scalar decoder's return, clear the fallback value, reload the tag
and push the conditional-select continuation. -/
theorem ecdh_select_entry {h e ret state initial args f g n m tick first decoded live}
    (v : EntryView e.after initial) (rc : Reached installed h e.before)
    (ep : Endpoint installed h e.before state) (call : CryptoCall .p256 e ret)
    (machine : MachineReady initial) (valid : ecdhOp.valid initial args) (fp : Footprint v .p256)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (base : EcdhAt v tick 0x106892 live) (path : Advances (returnBoundary initial) tick initial decoded)
    (entry : Scalar.Entry initial first args.1) (result : CalleeResult first decoded (returnBoundary initial) 33 72)
    (value : Nat256At decoded (stackPtr initial-128) (Arith.uint args.1)) (tag : decoded.external[stackPtr initial-96]? = some 1) :
    ∃ cleared c, Advances (returnBoundary initial) 11 decoded c ∧ (clearEffect decoded).Holds decoded cleared ∧
      c.regValue .rsi = stackPtr initial-456 ∧ CalleePre c (returnBoundary initial) 0x113260 32 32 16 ∧
      Nat256At c (c.regValue .rdx) (Arith.uint args.1) ∧ (c.regValue .rcx).setWidth 8=1 ∧
      stackPtr c = stackPtr initial-512 ∧ c.regValue .rdi=stackPtr initial-264 ∧ c.regValue .rdx=stackPtr initial-128 ∧
      c.regValue .r14=stackPtr initial-264 ∧ (c.regValue .rbp).setWidth 8=1 ∧ (returnBoundary c).rip=0x1068d7 ∧
      AgreesExcept (selectComponents initial) cleared c ∧ EcdhAt v (tick+11) 0x113260 live := by
  have key : (operation .ecdh).2.image ≠ .aesGcm := by decide
  have raw := valid.choose_spec
  have rsp : stackPtr decoded = stackPtr initial-504 := by
    have h : stackPtr decoded = stackPtr first+8 := result.rsp
    rw [h,entry.rsp]; simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]; rfl
  obtain ⟨cleared,four,ready,effect⟩ := clear_after_decode_exact raw entry result
  have loaded := clear_loaded_after raw rsp effect result.loaded
  have bindings := bindingsSupported_of_ready_agrees result.bindingsSupported ready effect.agrees
  have machineC := supportedMachine_of_ready_agrees result.machine ready effect.agrees
  have direction := effect.agrees.directionFlagClear
    (by simp [clearEffect,Effect.components]) result.directionFlag
  have stack : stackPtr cleared = stackPtr initial-504 :=
    (effect.agrees.read (n := 64) (r := 4) (by simp [clearEffect,Effect.components])).trans rsp
  have rbx : cleared.regValue .rbx = stackPtr initial-128 :=
    (effect.agrees.read (n := 64) (r := 3) (by simp [clearEffect,Effect.components])).trans
      (entry.result_registers raw result).1
  have selectedTag : cleared.external[stackPtr initial-96]? = some 1 := by
    have same := clear_preserved raw rsp effect (offset := 96) (len := 1)
      (by decide) (by decide) (i := 0) (by decide)
    simp only [BitVec.add_zero] at same
    exact same.trans tag
  have selectedValue : Nat256At cleared (stackPtr initial-128) (Arith.uint args.1) := by
    refine ⟨value.1,fun i hi => ?_⟩
    have same := clear_preserved raw rsp effect (offset := 128) (len := 32)
      (by decide) (by decide) hi
    exact same.trans (value.2 i hi)
  obtain ⟨c,seven,input,pre,scalar,choice,spC,out,peer,r14,rbp,ra,ag⟩ := select_enter_exact raw bindings machineC direction loaded
    (fun a ha => effect.agrees.grow a (result.allocated a (entry.allocated a ha))) entry.pre.outerBoundary effect.rip
    stack rbx selectedTag selectedValue
  have p10 := ecdh_select_arguments v rc ep call machine valid fp src base path (result.rip.trans entry.ret) rsp
  have pushed := p10.push key v rc ep call machine valid fp src (target := 0x113260) (value := .imm 0x1068d7)
    (StackPush.register rfl rfl rfl) (fun a hit bad => call_stack_avoids raw a hit (.inr bad)) (by decide) (by decide)
  exact ⟨cleared,c,four.trans seven,effect,input,pre,scalar,choice,spC,out,peer,r14,rbp,ra,ag,pushed.paired,
    fun here => (pushed.position here).1⟩

end ProvableZdr.Gate.CryptoBridge.P256Body
