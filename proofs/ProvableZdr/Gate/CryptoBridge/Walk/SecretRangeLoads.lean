import P256.Proofs.SecretKeyFromBytes.Scalar.Status
import ProvableZdr.Gate.CryptoBridge.Walk.ReadBeLimb

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open Prelude P256.Proofs.Program P256.Proofs.SecretKeyFromBytes.Scalar
attribute [local instance] bodyBindings

private abbrev limbLoad (pc : BitVec 64) (off : BitVec 8) (dst : BitVec 5) : ScalarLoad :=
  ⟨pc,5,.sib 4 none 0 (.d8 off),64,dst⟩

set_option maxHeartbeats 1200000 in
/-- Check the ReadBe success byte and load the four 64-bit limbs in the wrapper's
stack frame. Each load retains RSP, including after peer decisions. -/
theorem secret_range_limbs_at_depth {h e ret state initial input u tick f g n m}
    (v : EntryView e.after initial) (rc : Reached installed h e.before)
    (ep : Endpoint installed h e.before state) (call : CryptoCall .p256 e ret)
    (machine : MachineReady initial) (valid : secretOp.valid initial input) (fp : Footprint v .p256)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (base : SecretAt v tick 0x101ae5) (path : Advances (returnBoundary initial) tick initial u)
    (decoded : DecodedState initial u input) : StackPush.Located table (Wrapper.secretKey.writeFootprint (CryptoImage.p256.output e.after)
      (stackPtr e.after).toNat (stackPtr e.after).toNat) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after (tick+6) GuardOp.live 0x101b01 216 := by
  have key : (operation .secretKey).2.image ≠ .aesGcm := by decide
  have outside : ¬ P256.Spec.Program.Routines.InProgram (returnBoundary initial).rip := by
    obtain ⟨_,validCall⟩ := valid
    exact outer_boundary validCall machine.2 machine.1
  obtain ⟨a,checked,_,ip,agree⟩ := scalar_status (readyToStep decoded.machine decoded.bindingsSupported)
    decoded.loaded decoded.rip decoded.status outside
  have cmp : SecretAt v (tick+1) 0x101ae7 := base.step key v rc ep call machine valid fp src
    (action := .write (fun _ => True)) (by check_register_row) (fun _ _ => trivial)
  have accepted : SecretAt v (tick+2) 0x101aed := cmp.guardTo key v rc ep call machine valid fp src
    (op := .branch (.conditional 5) 6 0x1c1) (GuardOp.register rfl ⟨by decide,by decide⟩ rfl rfl) ⟨a,path.trans checked,ip⟩
  have positioned : StackPush.Located table _ _ _ _ _ _ (tick+2) GuardOp.live 0x101aed 216 :=
    ⟨accepted.paired,fun here => by
      have eq := RunResult.outOfFuel.inj (Option.some.inj (here.rawAdvances.1.symm.trans (path.trans checked)))
      rw [eq]
      exact ⟨ip,(agree.read (n := 64) (r := 4) (by simp)).trans decoded.rsp⟩⟩
  have first := RegisterEffect.AtPC.stackLoadAtDepth key v rc ep call machine valid fp src (limbLoad 0x101aed 40 15)
    (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) positioned (displacement := 40) (offset := 176)
    (fun _ => rfl) rfl (by decide) (by decide) (by decide)
  have second := RegisterEffect.AtPC.stackLoadAtDepth key v rc ep call machine valid fp src (limbLoad 0x101af2 48 12)
    (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) first (displacement := 48) (offset := 168)
    (fun _ => rfl) rfl (by decide) (by decide) (by decide)
  have third := RegisterEffect.AtPC.stackLoadAtDepth key v rc ep call machine valid fp src (limbLoad 0x101af7 56 13)
    (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) second (displacement := 56) (offset := 160)
    (fun _ => rfl) rfl (by decide) (by decide) (by decide)
  have fourth := RegisterEffect.AtPC.stackLoadAtDepth key v rc ep call machine valid fp src (limbLoad 0x101afc 64 5)
    (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) third (displacement := 64) (offset := 152)
    (fun _ => rfl) rfl (by decide) (by decide) (by decide)
  exact fourth

end ProvableZdr.Gate.CryptoBridge.P256Body
