import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.Prologues
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.NestedLoad
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.NestedStore
import P256.Proofs.Sec1Serialize.Entry

namespace ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open Prelude P256.Proofs.Program P256.Proofs.Sec1Serialize
attribute [local instance] bodyBindings

private abbrev compressionStore : ScalarStore := ⟨0x110d81,4,.sib 4 none 0 (.d8 12),32,.move (.reg 2)⟩

/-- Save the uncompressed mode at callee RSP minus 300 and retain the
affine input pointer in R14 before Montgomery conversion. -/
theorem serializerEntry {h e ret state initial f g n m j s live} {w : Wrapper} {args : (operation w).1}
    (image : (operation w).2.image = .p256) (key : (operation w).2.image ≠ .aesGcm)
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (path : Advances (returnBoundary initial) j initial s) (base : BodyAt w key v j 0x110d70 live)
    (pre : CalleePre s (returnBoundary initial) 0x110d70 72 65 328) (zero : s.regValue .rdx = 0)
    (inside : ∀ a, (Stack.region s 328).Contains a → outerFrame w e a) :
    ∃ t, Advances (returnBoundary initial) 9 s t ∧ ScalarFrame.FrameState s t 65 328 312 ∧
      t.RIP = 0x110d88 ∧ t.regValue .rsi = s.regValue .rsi ∧ t.regValue .r14 = s.regValue .rsi ∧
      t.regValue .rdi = s.regValue .rdi ∧ compressionFlag s t ∧ BodyAt w key v (j+9) 0x110d88 GuardOp.live := by
  obtain ⟨p7,a,toA,frame,_⟩ := serializerPrologue image key v rc ep call machine valid fp src path base pre inside
  have addr : compressionStore.addr a = stackPtr s - 300 :=
    ScalarFrame.scalar_stack_address (frameOffset := 312) frame.rsp (offset := 12) (by decide) (by decide)
  have p8 := stackMove key v rc ep call machine valid fp src compressionStore
    (inP256Table (F := fun t => compressionStore.Registered t) image (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl rfl))
    rfl p7 toA path (by omega) pre.stack (pre.avoids _ (by simp)) inside (offset := 300) addr (by decide) (by decide) (by decide)
  obtain ⟨t,nine,st,ip,si,r14,di,flag⟩ := entry_correct pre zero
  exact ⟨t,nine,st,ip,si,r14,di,flag,p8.step key v rc ep call machine valid fp src (action := .keep)
    (inP256Table (F := fun t => RegisterEffect.Registered t _ _ _) image (by check_register_row)) (fun _ h => h)⟩

end ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
