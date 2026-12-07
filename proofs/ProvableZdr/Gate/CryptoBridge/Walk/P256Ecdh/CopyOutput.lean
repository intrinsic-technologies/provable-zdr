import P256.Proofs.EcdhWrapper.Finish.Copy.Capacity
import ProvableZdr.Gate.CryptoBridge.Walk.StackLoad
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Output
import ProvableZdr.Gate.CryptoBridge.Walk.StackOffsetStore

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Prelude Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Spec.Program.Routines P256.Proofs.Program P256.Proofs.EcdhWrapper.Finish.Copy
attribute [local instance] bodyBindings

section
variable {h e ret state initial args f g n m}
variable (v : EntryView e.after initial) (rc : Reached installed h e.before)
  (ep : Endpoint installed h e.before state) (call : CryptoCall .p256 e ret)
  (machine : MachineReady initial) (valid : ecdhOp.valid initial args) (fp : Footprint v .p256)
  (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)

include v rc ep call machine valid fp src in
private theorem copyOutputWords {tick s} (base : EcdhAt v tick 0x106be4)
    (path : Advances (returnBoundary initial) tick initial s) (ip : s.RIP = 0x106be4)
    (sp : stackPtr s = stackPtr initial-504) (origins : CopyStoreOrigins initial s) :
    EcdhAt v (tick+9) 0x106c0c := by
  have key : (operation .ecdh).2.image ≠ .aesGcm := by decide
  have p0 : StackPush.Located table _ _ _ _ _ _ tick GuardOp.live 0x106be4 504 :=
    ⟨base.paired,fun here => (show _root_.Crypto.RawPrefix (returnBoundary initial) initial tick
      (fun r => r.RIP = 0x106be4 ∧ stackPtr r = stackPtr initial-504) from ⟨s,path,ip,sp⟩).atState here.rawAdvances.1⟩
  have address (site : _root_.Crypto.StoreOrigin) (member : site ∈ copyStores) {r p k}
      (here : EcdhReach v (tick+site.tick) r p k) : r.regValue site.base = initial.regValue .rcx :=
    (here.blockObservation path (origins site member)).2
  have p1 := RegisterEffect.AtPC.stackLoadAtDepth key v rc ep call machine valid fp src
    ⟨0x106be4,5,.sib 4 none 0 (.d8 24),64,0⟩ (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) p0
    (displacement := 24) (offset := 480) (fun _ => rfl) rfl (by decide) (by decide) (by decide)
  have p2 := RegisterEffect.AtPC.stackLoadAtDepth key v rc ep call machine valid fp src
    ⟨0x106be9,5,.sib 4 none 0 (.d8 32),64,1⟩ (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) p1
    (displacement := 32) (offset := 472) (fun _ => rfl) rfl (by decide) (by decide) (by decide)
  have word2 := ecdh_output_word v rc ep call machine valid fp src
    ⟨0x106bee,4,.base 1 (.d8 32),64,.move (.reg 0)⟩
    (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) rfl rfl
    ⟨p2.paired,fun here => (p2.position here).1⟩ (off := 32) (by decide)
    (fun here => congrArg (· + 32) (address ⟨2,0x106bee,.rcx,32,8⟩ (by simp [copyStores]) here))
  have p3 := RegisterEffect.AtPC.withStack src p2 word2 ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
  have p4 := RegisterEffect.AtPC.stackLoadAtDepth key v rc ep call machine valid fp src
    ⟨0x106bf2,5,.sib 4 none 0 (.d8 16),64,0⟩ (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) p3
    (displacement := 16) (offset := 488) (fun _ => rfl) rfl (by decide) (by decide) (by decide)
  have word4 := ecdh_output_word v rc ep call machine valid fp src
    ⟨0x106bf7,4,.base 1 (.d8 24),64,.move (.reg 0)⟩
    (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) rfl rfl
    ⟨p4.paired,fun here => (p4.position here).1⟩ (off := 24) (by decide)
    (fun here => congrArg (· + 24) (address ⟨4,0x106bf7,.rcx,24,8⟩ (by simp [copyStores]) here))
  have p5 := RegisterEffect.AtPC.withStack src p4 word4 ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
  have p6 := RegisterEffect.AtPC.stackLoadAtDepth key v rc ep call machine valid fp src
    ⟨0x106bfb,4,.sib 4 none 0 .none,64,0⟩ (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) p5
    (displacement := 0) (offset := 504) (fun _ => rfl) rfl (by decide) (by decide) (by decide)
  have p7 := RegisterEffect.AtPC.stackLoadAtDepth key v rc ep call machine valid fp src
    ⟨0x106bff,5,.sib 4 none 0 (.d8 8),64,2⟩ (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) p6
    (displacement := 8) (offset := 496) (fun _ => rfl) rfl (by decide) (by decide) (by decide)
  have word7 := ecdh_output_word v rc ep call machine valid fp src
    ⟨0x106c04,4,.base 1 (.d8 16),64,.move (.reg 2)⟩
    (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) rfl rfl
    ⟨p7.paired,fun here => (p7.position here).1⟩ (off := 16) (by decide)
    (fun here => congrArg (· + 16) (address ⟨7,0x106c04,.rcx,16,8⟩ (by simp [copyStores]) here))
  have p8 := RegisterEffect.AtPC.withStack src p7 word7 ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
  have word8 := ecdh_output_word v rc ep call machine valid fp src
    ⟨0x106c08,4,.base 1 (.d8 8),64,.move (.reg 0)⟩
    (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) rfl rfl
    ⟨p8.paired,fun here => (p8.position here).1⟩ (off := 8) (by decide)
    (fun here => congrArg (· + 8) (address ⟨8,0x106c08,.rcx,8,8⟩ (by simp [copyStores]) here))
  have p9 := RegisterEffect.AtPC.withStack src p8 word8 ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
  exact ⟨p9.paired,fun here => (p9.position here).1⟩

include v rc ep call machine valid fp src in
/-- Reload the original capacity and pair all four stores of the output payload. -/
theorem ecdh_copy_output {tick s live} (base : EcdhAt v tick 0x106bd5 live)
    (path : Advances (returnBoundary initial) tick initial s) (ready : ReadyToStep s)
    (loaded : ProgramLoaded s)
    (grow : ∀ a : BitVec 64, (initial.external[a]?).isSome → (s.external[a]?).isSome)
    (sp : stackPtr s = stackPtr initial-504) (ip : s.RIP = 0x106bd5)
    (out : memLoad s.external (stackPtr initial-472) 64 = initial.regValue .rcx)
    (cap : memLoad s.external (stackPtr initial-464) 64 = initial.regValue .r8) :
    EcdhAt v (tick+12) 0x106c0c := by
  have key : (operation .ecdh).2.image ≠ .aesGcm := by decide
  have raw := valid.choose_spec
  have outside := outer_boundary raw machine.2 machine.1
  obtain ⟨a,three,rd,ipA,_,same⟩ := check_capacity raw outside ready loaded grow sp ip cap
  have mem := same.external (by simp [Component.Covers])
  have spA : stackPtr a = stackPtr initial-504 := (same.read (n := 64) (r := 4) (by simp)).trans sp
  have textA : ProgramLoaded a := by simpa only [ProgramLoaded,mem] using loaded
  have outA : memLoad a.external (stackPtr initial-472) 64 = initial.regValue .rcx := by simpa only [mem] using out
  have rawA := path.trans three
  have p0 : StackPush.Located table _ _ _ _ _ _ tick live 0x106bd5 504 :=
    ⟨base.paired,fun here => (show _root_.Crypto.RawPrefix (returnBoundary initial) initial tick
      (fun r => r.RIP = 0x106bd5 ∧ stackPtr r = stackPtr initial-504) from ⟨s,path,ip,sp⟩).atState here.rawAdvances.1⟩
  have p1 := RegisterEffect.AtPC.stackLoadAtDepth key v rc ep call machine valid fp src
    ⟨0x106bd5,5,.sib 4 none 0 (.d8 40),64,8⟩ (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) p0
    (displacement := 40) (offset := 464) (fun _ => rfl) rfl (by decide) (by decide) (by decide)
  have loadedCap : EcdhAt v (tick+1) 0x106bda live := ⟨p1.paired,fun here => (p1.position here).1⟩
  have cmp : EcdhAt v (tick+2) 0x106bde := loadedCap.step key v rc ep call machine valid fp src
    (action := .write (fun _ => True)) (by check_register_row) (fun _ _ => trivial)
  have ok : EcdhAt v (tick+3) 0x106be4 := cmp.guardTo key v rc ep call machine valid fp src
    (op := .branch (.conditional 6) 6 0x10f) (GuardOp.register rfl ⟨by decide,by decide⟩ rfl rfl)
    ⟨a,rawA,ipA⟩
  have origins := (copy_words_with_origins raw outside rd textA (fun a h => same.grow a (grow a h)) spA ipA outA).2
  exact copyOutputWords v rc ep call machine valid fp src ok rawA ipA spA origins

end
end ProvableZdr.Gate.CryptoBridge.P256Body
