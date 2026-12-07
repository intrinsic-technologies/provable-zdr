import P256.Proofs.EcdhWrapper.Peer.Result
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.PeerCopy
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.PeerFlag

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Prelude Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Spec.Program P256.Spec.Program.Routines P256.Proofs.Program P256.Proofs.EcdhWrapper.Peer.Result
attribute [local instance] bodyBindings

/-- Pair the accepted affine result check, the four REP setup instructions,
and all nine word copies before entering the DH argument block. -/
theorem ecdh_peer_transfer {h e ret state initial args f g n m tick s live}
    (v : EntryView e.after initial) (rc : Reached installed h e.before)
    (ep : Endpoint installed h e.before state) (call : CryptoCall .p256 e ret)
    (machine : MachineReady initial) (valid : ecdhOp.valid initial args) (fp : Footprint v .p256)
    (cursor : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (base : EcdhAt v tick 0x106b85 live) (path : Advances (returnBoundary initial) tick initial s)
    (hb : MachineRamUnitStrideDecodable bodyBindings s) (hm : SupportedIntegerMachineState bodyBindings.processor s)
    (direction : DirectionFlagUnset s) (loaded : ProgramLoaded s)
    (grow : ∀ a : BitVec 64, (initial.external[a]?).isSome → (s.external[a]?).isSome)
    (rip : s.RIP=0x106b85) (rsp : stackPtr s=stackPtr initial-504)
    (tag : s.external[stackPtr initial-56]? = some 1) : EcdhAt v (tick+18) 0x106bc5 := by
  have key : (operation .ecdh).2.image ≠ .aesGcm := by decide
  have raw := valid.choose_spec
  have outside := outer_boundary raw machine.2 machine.1
  have at5 := ecdh_peer_flag v rc ep call machine valid fp cursor base path (readyToStep hm hb) loaded grow rip rsp tag
  obtain ⟨a,ra,readyA,ia,ga⟩ := flag raw outside (readyToStep hm hb) loaded grow rip rsp tag
  have ga' : AgreesExcept (components initial) s a := ga.mono (by simp [components])
  have la := loaded_after raw ga' loaded
  have ha := bindingsSupported_of_ready_agrees hb readyA ga
  have ma := supportedMachine_of_ready_agrees hm readyA ga
  have da := ga.directionFlagClear (by simp) direction
  have sa : stackPtr a=stackPtr initial-504 := (ga.read (n := 64) (r := 4) (by simp)).trans rsp
  obtain ⟨b,rb,readyB,_,eb,_⟩ := setup_checked (returnBoundary initial) outside _
    (_root_.Crypto.BlockRow.ignore setupRows).checked a readyA
    (programText_slice (programLoaded_codeIn la) 0x6baa setupBytes
      (by decide) (by decide +kernel)) ia
  have gb : AgreesExcept [.reg 2,.reg 6,.reg 1,.reg 7,.rip] a b := by
    simpa [setupEffect,Effect.components,Write.component,Operand.component] using eb.agrees
  have mb := gb.external (by simp [Component.Covers])
  have lb : ProgramLoaded b := by simpa only [ProgramLoaded,mb] using la
  have hbB := bindingsSupported_of_ready_agrees ha readyB gb
  have db := gb.directionFlagClear (by simp) da
  have dst : b.regValue .rdx=stackPtr initial-336#64 := by
    have h : b.regValue .rdx=stackPtr a+168 := eb.writes.1
    rw [h,sa]; simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]; rfl
  have src : b.regValue .rsi=stackPtr initial-128#64 := by
    have h : b.regValue .rsi=stackPtr a+376 := eb.writes.2.1
    rw [h,sa]; simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]; rfl
  have dest : b.regValue .rdi=stackPtr initial-336#64 := by
    have h : b.regValue .rdi=stackPtr a+168 := eb.writes.2.2.2
    rw [h,sa]; simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]; rfl
  have at6 : EcdhAt v (tick+6) 0x106bb2 := at5.step key v rc ep call machine valid fp cursor
    (action := .keep) (by check_register_row) (fun _ h => h)
  have at7 : EcdhAt v (tick+7) 0x106bba := at6.step key v rc ep call machine valid fp cursor
    (action := .keep) (by check_register_row) (fun _ h => h)
  have at8 : EcdhAt v (tick+8) 0x106bbf := at7.step key v rc ep call machine valid fp cursor
    (action := .keep) (by check_register_row) (fun _ h => h)
  have at9 : EcdhAt v (tick+9) 0x106bc2 := at8.step key v rc ep call machine valid fp cursor
    (action := .keep) (by check_register_row) (fun _ h => h)
  exact ecdh_peer_copy v rc ep call machine valid fp cursor at9 ((path.trans ra).trans rb)
    readyB db lb (fun x hx => gb.grow x (ga.grow x (grow x hx))) eb.rip src dest eb.writes.2.2.1

end ProvableZdr.Gate.CryptoBridge.P256Body
