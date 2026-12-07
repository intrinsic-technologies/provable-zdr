import P256.Proofs.Ecdh.Initial.Prefix.Choice
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Choice
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.DhEntry
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.DhPrepare
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.ProjectiveCopy

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Prelude Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Spec.Program P256.Spec.Program.Routines P256.Proofs.Program
open P256.Proofs.Ecdh.Initial.Prefix P256.Proofs.Common.Instructions.LegacyLoad
attribute [local instance] bodyBindings

section
variable {h e ret state initial args f g n m}
variable (v : EntryView e.after initial) (rc : Reached installed h e.before)
  (ep : Endpoint installed h e.before state) (call : CryptoCall .p256 e ret)
  (machine : MachineReady initial) (valid : ecdhOp.valid initial args) (fp : Footprint v .p256)
  (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)

include v rc ep call machine valid fp src in
/-- Load the affine infinity flag and return it through the nested Choice call. -/
theorem ecdh_identity_choice {tick s t point live}
    (base : EcdhAt v tick 0x1000de live) (path : Advances (returnBoundary initial) tick initial t)
    (pre : P256.Proofs.Ecdh.Pre s (returnBoundary initial)) (stage : IdentityCopied s t point)
    (peer : P256.Proofs.Sec1.AffineAt s (s.regValue .rdx) point)
    (start : stackPtr s = stackPtr initial-512) (arg : s.regValue .rdx = stackPtr initial-336)
    (grow : ∀ a : BitVec 64, (initial.external[a]?).isSome → (s.external[a]?).isSome) :
    ∃ u, Advances (returnBoundary initial) 7 t u ∧ P256.Proofs.Ecdh.Initial.Copied s u point ∧
      EcdhAt v (tick+7) 0x1000e6 := by
  obtain ⟨u,run,result⟩ := P256.Proofs.Ecdh.Initial.Prefix.choice pre stage peer
  have readable : MemReadable t (t.regValue .rdx + 64) 4 := by
    rw [stage.peer]
    exact peer_readable pre stage.toFrameState (by decide)
  obtain ⟨q,one,ready,eff⟩ :=
    (mov_r32_m32_legacy_effect_step 0x1000de 7 (.base 2 (.d8 64)) (by decide) rfl rfl).advances
      (readyToStep stage.machine stage.bindingsSupported)
      (programText_slice (programLoaded_codeIn stage.loaded) 0xde _ (by decide) (by decide +kernel))
      ⟨stage.rip,readable⟩ (boundary_ne_program pre.outerBoundary (inProgram_of_textOffset 0xe1 (by decide)))
  change (movR32M32LegacyEffect 0x1000de 7 (.base 2 (.d8 64)) t).Holds t q at eff
  have frame := stage.toFrameState.after_registers ready eff.agrees
    (by simp [movR32M32LegacyEffect,Effect.components,Component.Covers])
    (by simp [movR32M32LegacyEffect,Effect.components])
  have atCall : EcdhAt v (tick+1) 0x1000e1 live := ecdh_load_at v rc ep call machine valid fp src
    ⟨0x1000de,3,.base 2 (.d8 64),32,7⟩ (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) base
    (ecdh_peer_slot_read v rc ep call valid fp src (off := 64) (bytes := 4) (by decide)) (fun here =>
      congrArg (· + 64) ((show _root_.Crypto.RawPrefix (returnBoundary initial) initial tick
        (fun r => r.regValue .rdx = stackPtr initial-336) from ⟨t,path,stage.peer.trans arg⟩).atState here.rawAdvances.1))
  have sp : stackPtr q = stackPtr initial-2568 := by rw [frame.rsp,start,BitVec.sub_sub]; rfl
  obtain ⟨_,_,_,_,_,_,_,finished⟩ := ecdh_choice_at_depth v rc ep call machine valid fp src
    2568 (by decide) (by decide) 0xe1 0x18f8a (by decide) (by decide +kernel) (by decide)
    (StackPush.register rfl rfl rfl) atCall (path.trans one) ready frame.loaded
    (fun a ha => frame.allocated a (grow a ha)) sp eff.rip
  exact ⟨u,run,result,finished⟩

include v rc ep call machine valid fp src in
/-- Execute the first 58 hardware instructions of the ECDH subroutine, including
the identity-point REP loop and the nested Choice return. -/
theorem ecdh_dh_initial_copy {tick s point live} (base : EcdhAt v tick 0x100000 live)
    (path : Advances (returnBoundary initial) tick initial s) (pre : P256.Proofs.Ecdh.Pre s (returnBoundary initial))
    (start : stackPtr s = stackPtr initial-512) (arg : s.regValue .rdx = stackPtr initial-336)
    (peer : P256.Proofs.Sec1.AffineAt s (s.regValue .rdx) point)
    (grow : ∀ a : BitVec 64, (initial.external[a]?).isSome → (s.external[a]?).isSome) :
    ∃ u, Advances (returnBoundary initial) 58 s u ∧ P256.Proofs.Ecdh.Initial.Copied s u point ∧
      EcdhAt v (tick+58) 0x1000e6 := by
  obtain ⟨_,_,_,_,_,paired⟩ := ecdh_dh_prologue v rc ep call machine valid fp src base path pre start
  obtain ⟨t,seven,frame,rip,_,same⟩ := frame_entry pre.toCalleePre
  obtain ⟨a,setup,prepared,site⟩ := ecdh_dh_prepare v rc ep call machine valid fp src paired (path.trans seven)
    pre frame start arg rip same peer
  obtain ⟨b,twelve,copied,choice⟩ := ecdh_identity_copy v rc ep call machine valid fp src site
    ((path.trans seven).trans setup) pre start prepared
  obtain ⟨u,done,complete,finished⟩ := ecdh_identity_choice v rc ep call machine valid fp src choice
    (((path.trans seven).trans setup).trans twelve) pre copied peer start arg grow
  exact ⟨u,((seven.trans setup).trans twelve).trans done,complete,finished⟩

end
end ProvableZdr.Gate.CryptoBridge.P256Body
