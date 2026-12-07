import P256.Proofs.EcdhWrapper.Nonzero.Zero
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.StackMoves
import ProvableZdr.Gate.CryptoBridge.Walk.PushSequence

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Prelude Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Spec P256.Spec.Program P256.Spec.Program.Routines P256.Proofs.Program P256.Proofs.EcdhWrapper
open P256.Proofs.SecretKeyFromBytes.Scalar (Nat256At)
attribute [local instance] bodyBindings

/-- The equality callee reads the selected scalar and zero and returns the comparison in AL. -/
abbrev EcdhScalarZeroRows : Prop :=
  ∀ x : Nat,
    NestedRows 0x1132c0 32 32 (fun s => [registerRegion s .rdi 32, registerRegion s .rsi 32])
      (fun s b => CalleePre s b 0x1132c0 32 32 32 ∧ Nat256At s (s.regValue .rdi) x ∧
        Nat256At s (s.regValue .rsi) 0)
      (fun s t => (t.regValue .rax).setWidth 8 = (if x=0 then 1 else 0) ∧
        AgreesExcept (P256.Proofs.Generate.Zero.clobbers s) s t)

/-- Pair the equality CALL with the body that compares the two live stack slots. -/
theorem ecdh_zero_call {h e ret state initial args f g n m tick s live x}
    (provider : EcdhScalarZeroRows)
    (v : EntryView e.after initial) (rc : Reached installed h e.before)
    (ep : Endpoint installed h e.before state) (call : CryptoCall .p256 e ret)
    (machine : MachineReady initial) (valid : ecdhOp.valid initial args) (fp : Footprint v .p256)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (base : EcdhAt v tick 0x106912 live) (path : Advances (returnBoundary initial) tick initial s)
    (outside : ¬ InProgram (returnBoundary initial).rip)
    (hb : MachineRamUnitStrideDecodable bodyBindings s) (hm : SupportedIntegerMachineState bodyBindings.processor s)
    (direction : DirectionFlagUnset s) (loaded : ProgramLoaded s)
    (grow : ∀ a : BitVec 64, (initial.external[a]?).isSome → (s.external[a]?).isSome)
    (rip : s.RIP=0x106912) (rsp : stackPtr s=stackPtr initial-504)
    (rdi : s.regValue .rdi=stackPtr initial-264) (rsi : s.regValue .rsi=stackPtr initial-336)
    (scalar : Nat256At s (stackPtr initial-264) x) (zero : Nat256At s (stackPtr initial-336) 0) :
    ∃ count t, Advances (returnBoundary initial) (1+count) s t ∧ ReadyToStep t ∧
      t.RIP = 0x106917 ∧ stackPtr t = stackPtr initial-504 ∧
      (t.regValue .rax).setWidth 8 = (if x=0 then 1 else 0) ∧
      AgreesExcept (Nonzero.clobbers initial) s t ∧ EcdhAt v (tick+1+count) 0x106917 (fun _ => False) := by
  have key : (operation .ecdh).2.image ≠ .aesGcm := by decide
  obtain ⟨c,one,pre,left,right,depth,dst,input,retPC,pushEffect⟩ := Nonzero.zero_entry
    valid.choose_spec outside hb hm direction loaded grow rip rsp rdi rsi scalar zero
  have p := ecdh_locate v base path rip (depth := 504) rsp
  have push := p.push key v rc ep call machine valid fp src (target := 0x1132c0) (value := .imm 0x106917)
    (StackPush.register rfl rfl rfl) (fun a hit bad => call_stack_avoids valid.choose_spec a hit (.inr bad))
    (by decide) (by decide)
  have entered : EcdhAt v (tick+1) 0x1132c0 live := ⟨push.paired,fun here => (push.position here).1⟩
  have readLeft := ecdh_nested_reads v rc ep call valid fp src (offset := 264) (bytes := 32) dst
    (by decide) (by decide)
  have readRight := ecdh_nested_reads v rc ep call valid fp src (offset := 336) (bytes := 32) input
    (by decide) (by decide)
  have room := ecdh_nested_dest v call valid (offset := 264) (depth := 512) (bytes := 32) (reserve := 32)
    dst depth (by decide) (by decide) (by decide)
  obtain ⟨count,t,run,result,⟨al,ag⟩,after⟩ := provider x .ecdh rfl args v rc ep call machine valid fp
    src (path.trans one) (nestedEntry entered) ⟨pre,left,right⟩ (by simpa using And.intro readLeft readRight) room
  refine ⟨count,t,one.trans run,readyToStep result.machine result.bindingsSupported,result.rip.trans retPC,
    ?_,al,?_,retPC ▸ after⟩
  · have sp : stackPtr t = stackPtr c+8 := result.rsp
    rw [sp,depth]
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    rfl
  · simp only [P256.Proofs.Generate.Zero.clobbers,P256.Proofs.Generate.Zero.prefixClobbers,
      depth,BitVec.sub_sub,BitVec.reduceAdd] at ag
    exact (pushEffect.trans ag).mono (by simp [Nonzero.clobbers])

end ProvableZdr.Gate.CryptoBridge.P256Body
