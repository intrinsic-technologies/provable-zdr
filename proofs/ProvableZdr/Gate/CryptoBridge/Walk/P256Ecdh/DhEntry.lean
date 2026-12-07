import P256.Proofs.EcdhWrapper.Multiply
import P256.Proofs.Ecdh.Initial.Prefix.Prologue
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Input
import ProvableZdr.Gate.CryptoBridge.Walk.StackPreservation

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Prelude Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Spec.Program P256.Spec.Program.Routines P256.Proofs.Program P256.Proofs.EcdhWrapper
attribute [local instance] bodyBindings

section
variable {h e ret state initial args f g n m}
variable (v : EntryView e.after initial) (rc : Reached installed h e.before)
  (ep : Endpoint installed h e.before state) (call : CryptoCall .p256 e ret)
  (machine : MachineReady initial) (valid : ecdhOp.valid initial args) (fp : Footprint v .p256)
  (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)

include v rc ep call machine valid fp src in
/-- Set up the DH routine's three arguments and push its return word. -/
theorem ecdh_dh_entry {tick s d point live} (base : EcdhAt v tick 0x106bc5 live)
    (path : Advances (returnBoundary initial) tick initial s)
    (hb : MachineRamUnitStrideDecodable bodyBindings s) (hm : SupportedIntegerMachineState bodyBindings.processor s)
    (direction : DirectionFlagUnset s) (loaded : ProgramLoaded s)
    (grow : ∀ a : BitVec 64, (initial.external[a]?).isSome → (s.external[a]?).isSome)
    (rip : s.RIP=0x106bc5) (rsp : stackPtr s=stackPtr initial-504)
    (rdx : s.regValue .rdx=stackPtr initial-336)
    (scalar : P256.Proofs.SecretKeyFromBytes.Scalar.Nat256At s (stackPtr initial-160) d)
    (affine : P256.Proofs.Sec1.AffineAt s (stackPtr initial-336) point) :
    ∃ t, Advances (returnBoundary initial) 3 s t ∧ Multiply.Entered initial s t d point ∧
      EcdhAt v (tick+3) 0x100000 live := by
  have key : (operation .ecdh).2.image ≠ .aesGcm := by decide
  have raw := valid.choose_spec
  obtain ⟨t,three,entered⟩ := Multiply.enter_correct machine.1 machine.2 raw hb hm direction loaded grow rip rsp rdx scalar affine
  have p0 : StackPush.Located table _ _ _ _ _ _ tick live 0x106bc5 504 :=
    ⟨base.paired,fun here => (show _root_.Crypto.RawPrefix (returnBoundary initial) initial tick
      (fun r => r.RIP = 0x106bc5 ∧ stackPtr r = stackPtr initial-504) from ⟨s,path,rip,rsp⟩).atState here.rawAdvances.1⟩
  have a1 : EcdhAt v (tick+1) 0x106bc8 live := base.step key v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  have p1 := RegisterEffect.AtPC.withStack src p0 a1 ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
  have a2 : EcdhAt v (tick+2) 0x106bd0 live := a1.step key v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  have p2 := RegisterEffect.AtPC.withStack src p1 a2 ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
  have pushed := p2.push key v rc ep call machine valid fp src (target := 0x100000) (value := .imm 0x106bd5)
    (StackPush.register rfl rfl rfl) (fun a hit inTable => call_stack_avoids raw a hit (.inr inTable))
    (by decide) (by decide)
  exact ⟨t,three,entered,pushed.paired,fun here => (pushed.position here).1⟩

include v rc ep call machine valid fp src in
/-- Pair the six saved registers and the allocation of 2008 more stack bytes. -/
theorem ecdh_dh_prologue {tick s live} (base : EcdhAt v tick 0x100000 live)
    (path : Advances (returnBoundary initial) tick initial s)
    (pre : P256.Proofs.Ecdh.Pre s (returnBoundary initial)) (rsp : stackPtr s = stackPtr initial-512) :
    ∃ t, Advances (returnBoundary initial) 7 s t ∧ ScalarFrame.FrameState s t 32 3464 2056 ∧
      t.external = saveMemory s ∧ AgreesExcept (saveFrame s ++ [.flags]) s t ∧ EcdhAt v (tick+7) 0x100011 := by
  have key : (operation .ecdh).2.image ≠ .aesGcm := by decide
  have raw := valid.choose_spec
  have pages : (Stack.region initial 4104).Avoids InPageTables := fun a hit bad => call_stack_avoids raw a hit (.inr bad)
  obtain ⟨t,seven,frame,_,saved,same⟩ := P256.Proofs.Ecdh.Initial.Prefix.frame_entry pre.toCalleePre
  have p0 : StackPush.Located table _ _ _ _ _ _ tick live 0x100000 512 :=
    ⟨base.paired,fun here => (show _root_.Crypto.RawPrefix (returnBoundary initial) initial tick
      (fun r => r.RIP = 0x100000 ∧ stackPtr r = stackPtr initial-512) from ⟨s,path,pre.rip,rsp⟩).atState here.rawAdvances.1⟩
  have p1 := p0.push key v rc ep call machine valid fp src (target := 0x100001) (value := .reg 5)
    (StackPush.register rfl rfl rfl) pages (by decide) (by decide)
  have p2 := p1.push key v rc ep call machine valid fp src (target := 0x100003) (value := .reg 15)
    (StackPush.register rfl rfl rfl) pages (by decide) (by decide)
  have p3 := p2.push key v rc ep call machine valid fp src (target := 0x100005) (value := .reg 14)
    (StackPush.register rfl rfl rfl) pages (by decide) (by decide)
  have p4 := p3.push key v rc ep call machine valid fp src (target := 0x100007) (value := .reg 13)
    (StackPush.register rfl rfl rfl) pages (by decide) (by decide)
  have p5 := p4.push key v rc ep call machine valid fp src (target := 0x100009) (value := .reg 12)
    (StackPush.register rfl rfl rfl) pages (by decide) (by decide)
  have p6 := p5.push key v rc ep call machine valid fp src (target := 0x10000a) (value := .reg 3)
    (StackPush.register rfl rfl rfl) pages (by decide) (by decide)
  have before : EcdhAt v (tick+6) 0x10000a live := ⟨p6.paired,fun here => (p6.position here).1⟩
  exact ⟨t,seven,frame,saved,same,before.step key v rc ep call machine valid fp src
    (action := .write (fun _ => True)) (by check_register_row) (fun _ _ => trivial)⟩

end
end ProvableZdr.Gate.CryptoBridge.P256Body
