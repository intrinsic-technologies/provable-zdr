import P256.Proofs.EcdhWrapper.Peer.Call
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.NestedStack
import ProvableZdr.Gate.CryptoBridge.Walk.StackPreservation

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Prelude Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Spec P256.Spec.Program.Routines P256.Proofs.Program P256.Proofs.EcdhWrapper
attribute [local instance] bodyBindings

/-- Set RSI and RDI for the uncompressed SEC1 decoder, push its return address,
and use its concrete result on the same state on which control returns. -/
theorem ecdh_peer_decode {h e ret state initial args f g n m tick s live}
    (provider : UncompressedAffineRows)
    (v : EntryView e.after initial) (rc : Reached installed h e.before)
    (ep : Endpoint installed h e.before state) (call : CryptoCall .p256 e ret)
    (machine : MachineReady initial) (valid : ecdhOp.valid initial args)
    (obs : ecdhOp.observed e.after args) (fp : Footprint v .p256)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (base : EcdhAt v tick 0x106b70 live) (path : Advances (returnBoundary initial) tick initial s)
    (hb : MachineRamUnitStrideDecodable bodyBindings s) (hm : SupportedIntegerMachineState bodyBindings.processor s)
    (df : DirectionFlagUnset s) (loaded : ProgramLoaded s)
    (grow : ∀ a : BitVec 64, (initial.external[a]?).isSome → (s.external[a]?).isSome)
    (rip : s.RIP = 0x106b70) (rsp : stackPtr s = stackPtr initial-504)
    (bytes : P256.Proofs.Sec1.EncodedPointAt s (stackPtr initial-264) args.2) :
    ∃ c n t, Advances (returnBoundary initial) 3 s c ∧ Advances (returnBoundary initial) n c t ∧
      CalleeResult c t (returnBoundary initial) 80 3360 ∧
      P256.Proofs.Sec1.AffineResultAt t (stackPtr initial-128) (Points.decodePoint args.2) ∧
      stackPtr c = stackPtr initial-512 ∧ c.regValue .rdi = stackPtr initial-128 ∧
      AgreesExcept (Peer.callComponents initial) s c ∧ EcdhAt v (tick+3+n) 0x106b85 (fun _ => False) := by
  have key : (operation .ecdh).2.image ≠ .aesGcm := by decide
  have raw := valid.choose_spec
  obtain ⟨c,three,input,pre,sp,out,retC,same⟩ := Peer.enter_exact raw hb hm df loaded grow
    (outer_boundary raw machine.2 machine.1) rip rsp bytes
  have p0 : StackPush.Located table _ _ _ _ _ _ tick live 0x106b70 504 :=
    ⟨base.paired,fun here => (show _root_.Crypto.RawPrefix (returnBoundary initial) initial tick
      (fun r => r.RIP = 0x106b70 ∧ stackPtr r = stackPtr initial-504) from ⟨s,path,rip,rsp⟩).atState here.rawAdvances.1⟩
  have a1 : EcdhAt v (tick+1) 0x106b78 live := base.step key v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  have p1 := RegisterEffect.AtPC.withStack src p0 a1 ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
  have a2 : EcdhAt v (tick+2) 0x106b80 live := a1.step key v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  have p2 := RegisterEffect.AtPC.withStack src p1 a2 ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
  have pushed := p2.push key v rc ep call machine valid fp src (target := 0x1100d0) (value := .imm 0x106b85)
    (StackPush.register rfl rfl rfl) (fun a hit inTable => call_stack_avoids raw a hit (.inr inTable))
    (by decide) (by decide)
  have entered : EcdhAt v (tick+3) 0x1100d0 live := ⟨pushed.paired,fun here => (pushed.position here).1⟩
  obtain ⟨size,tag⟩ := ecdhUncompressed obs
  have reads := ecdh_nested_reads v rc ep call valid fp src (offset := 264) (bytes := 65) input (by decide) (by decide)
  have dest := ecdh_nested_dest v call valid (offset := 128) (depth := 512) (bytes := 80) (reserve := 3360)
    out sp (by decide) (by decide) (by decide)
  obtain ⟨n,t,run,result,value,after⟩ := provider args.2 size tag .ecdh rfl args v rc ep call machine valid fp
    src (path.trans three) (nestedEntry entered) pre (by simpa using reads) dest
  exact ⟨c,n,t,three,run,result,out ▸ value,sp,out,same,retC ▸ after⟩

end ProvableZdr.Gate.CryptoBridge.P256Body
