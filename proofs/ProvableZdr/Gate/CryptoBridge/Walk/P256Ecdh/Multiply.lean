import P256.Proofs.Ecdh.Multiply
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.NestedStack
import ProvableZdr.Gate.CryptoBridge.Walk.PushSequence

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Prelude Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Spec P256.Spec.Program.Routines P256.Proofs.Program
attribute [local instance] bodyBindings

/-- Invoke the shared projective multiplication loop with the eight-point table
and 65 signed digit bytes prepared by the ECDH routine. -/
theorem ecdh_multiply_loop {h e ret state initial args f g n m tick start s d point live}
    (provider : ProjectiveLoopRows)
    (v : EntryView e.after initial) (rc : Reached installed h e.before)
    (ep : Endpoint installed h e.before state) (call : CryptoCall .p256 e ret)
    (machine : MachineReady initial) (valid : ecdhOp.valid initial args) (fp : Footprint v .p256)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (base : EcdhAt v tick 0x10033b live) (path : Advances (returnBoundary initial) tick initial s)
    (pre : P256.Proofs.Ecdh.Pre start (returnBoundary initial)) (sp : stackPtr start = stackPtr initial-512)
    (raw : P256.Proofs.Ecdh.Ready start s d point) :
    ∃ n t, Advances (returnBoundary initial) (1+n) s t ∧
      P256.Proofs.Ecdh.Multiplied start t (P256.Proofs.Projective.Multiply.model
        (P256.Proofs.ProjectiveWrapper.Decode.projective point) d) ∧
      EcdhAt v (tick+1+n) 0x100340 (fun _ => False) := by
  have key : (operation .ecdh).2.image ≠ .aesGcm := by decide
  have rsp : stackPtr s = stackPtr initial-2568 := by rw [raw.rsp,sp,BitVec.sub_sub]; rfl
  have p0 : StackPush.Located table _ _ _ _ _ _ tick live 0x10033b 2568 :=
    ⟨base.paired,fun here => (show _root_.Crypto.RawPrefix (returnBoundary initial) initial tick
      (fun r => r.RIP = 0x10033b ∧ stackPtr r = stackPtr initial-2568) from ⟨s,path,raw.rip,rsp⟩).atState here.rawAdvances.1⟩
  have pushed := p0.push key v rc ep call machine valid fp src (target := 0x103250) (value := .imm 0x100340)
    (StackPush.register rfl rfl rfl) (fun a hit bad => call_stack_avoids valid.choose_spec a hit (.inr bad))
    (by decide) (by decide)
  have entered : EcdhAt v (tick+1) 0x103250 live := ⟨pushed.paired,fun here => (pushed.position here).1⟩
  obtain ⟨c,one,st⟩ := P256.Proofs.Ecdh.enter_multiply_loop pre raw
  have tableAddr : c.regValue .rsi = stackPtr initial-2320 := by rw [st.src,sp,BitVec.sub_sub]; rfl
  have digitAddr : c.regValue .rcx = stackPtr initial-2488 := by rw [st.digitPtr,sp,BitVec.sub_sub]; rfl
  have out : c.regValue .rdi = stackPtr initial-2416 := by rw [st.dst,sp,BitVec.sub_sub]; rfl
  have depth : stackPtr c = stackPtr initial-2576 := by rw [st.frame.rsp,sp,BitVec.sub_sub]; rfl
  have tableReads := ecdh_nested_reads v rc ep call valid fp src (offset := 2320) (bytes := 768) tableAddr (by decide) (by decide)
  have digitReads := ecdh_nested_reads v rc ep call valid fp src (offset := 2488) (bytes := 65) digitAddr (by decide) (by decide)
  have dest := ecdh_nested_dest v call valid (offset := 2416) (depth := 2576) (bytes := 96) (reserve := 1400)
    out depth (by decide) (by decide) (by decide)
  obtain ⟨n,t,run,result,value,after⟩ := provider (P256.Proofs.Projective.table (P256.Proofs.ProjectiveWrapper.Decode.projective point))
    .ecdh rfl args v rc ep call machine valid fp src (path.trans one) (nestedEntry entered)
    ⟨st.pre,st.table⟩ (by simpa using And.intro tableReads digitReads) dest
  exact ⟨n,t,one.trans run,P256.Proofs.Ecdh.finish_multiply_loop pre st result value,st.ret ▸ after⟩

end ProvableZdr.Gate.CryptoBridge.P256Body
