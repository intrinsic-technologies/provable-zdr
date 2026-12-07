import ProvableZdr.Gate.CryptoBridge.Walk.P256ArenaPrefix
import P256.Proofs.PublicKeyWrapper.Entry.Save
import P256.Proofs.Sec1.Wrapper.Save
import P256.Proofs.EcdhWrapper.Save

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings
set_option maxRecDepth 8192

private abbrev frame (w : Wrapper) (e : Edge) := w.writeFootprint (CryptoImage.p256.output e.after)
  (stackPtr e.after).toNat (stackPtr e.after).toNat

/-- The measured publicKey prologue has initialized all five arena words and reached the argument-count check. -/
theorem publicKeyInitializedRows {h e ret state initial input f g n m}
    (v : EntryView e.after initial) (rc : Reached installed h e.before)
    (ep : Endpoint installed h e.before state) (call : CryptoCall .p256 e ret)
    (entry : e.after.RIP.toNat = publicOp.entry) (machine : MachineReady initial)
    (valid : publicOp.valid initial input) (obs : publicOp.observed e.after input) (fp : Footprint v .p256)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after) :
    RegisterEffect.AtPC table (frame .publicKey e) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after 13 0x101d58 GuardOp.live := by
  have key : (operation .publicKey).2.image ≠ .aesGcm := by decide
  have raw := valid.choose_spec
  obtain ⟨s,saved⟩ := P256.Proofs.PublicKeyWrapper.Entry.save_correct machine.1 machine.2 raw
  have allocated := StackPush.allocatedAt (w := .publicKey) (live := GuardOp.live) (depth := 344) key v rc ep call entry
    machine valid fp src saved.execution saved.rip saved.rsp
  have p0 := heapLengthLoad (w := .publicKey) key v rc ep call machine valid fp src raw obs.1.2.2.2
    ⟨0x101d21,8,.sib 4 none 0 (.d32 352),64,0⟩ (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl (fun _ => rfl) allocated
  have p1 := arenaMove (w := .publicKey) key v rc ep call machine valid fp src raw rfl (off := 0) (by decide)
    ⟨0x101d29,7,.rip 0x1fe2d0,64,.move (.reg 9)⟩ (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl)
    rfl rfl (fun _ => rfl) p0
  have p2 := arenaMove (w := .publicKey) key v rc ep call machine valid fp src raw rfl (off := 8) (by decide)
    ⟨0x101d30,7,.rip 0x1fe2d1,64,.move (.reg 0)⟩ (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl)
    rfl rfl (fun _ => rfl) p1
  have p3 := arenaMove (w := .publicKey) key v rc ep call machine valid fp src raw rfl (off := 16) (by decide)
    ⟨0x101d37,11,.rip 0x1fe2ce,64,.move (.imm 0)⟩ (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl)
    rfl rfl (fun _ => rfl) p2
  have p4 := arenaMove (w := .publicKey) key v rc ep call machine valid fp src raw rfl (off := 24) (by decide)
    ⟨0x101d42,11,.rip 0x1fe2cb,64,.move (.imm 1)⟩ (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl)
    rfl rfl (fun _ => rfl) p3
  exact arenaMove (w := .publicKey) key v rc ep call machine valid fp src raw rfl (off := 32) (by decide)
    ⟨0x101d4d,11,.rip 0x1fe2c8,64,.move (.imm 0)⟩ (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl)
    rfl rfl (fun _ => rfl) p4

/-- The measured sec1 prologue has initialized all five arena words and reached the argument-count check. -/
theorem sec1InitializedRows {h e ret state initial input f g n m}
    (v : EntryView e.after initial) (rc : Reached installed h e.before)
    (ep : Endpoint installed h e.before state) (call : CryptoCall .p256 e ret)
    (entry : e.after.RIP.toNat = sec1Op.entry) (machine : MachineReady initial)
    (valid : sec1Op.valid initial input) (obs : sec1Op.observed e.after input) (fp : Footprint v .p256)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after) :
    RegisterEffect.AtPC table (frame .sec1 e) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after 10 0x101813 GuardOp.live := by
  have key : (operation .sec1).2.image ≠ .aesGcm := by decide
  have raw := valid.choose_spec
  obtain ⟨s,saved⟩ := P256.Proofs.Sec1.Wrapper.save_correct machine.1 machine.2 raw
  have allocated := StackPush.allocatedAt (w := .sec1) (live := GuardOp.live) (depth := 232) key v rc ep call entry
    machine valid fp src saved.execution saved.rip saved.rsp
  have p0 := heapLengthLoad (w := .sec1) key v rc ep call machine valid fp src raw obs.1.2.2.2
    ⟨0x1017dc,8,.sib 4 none 0 (.d32 240),64,0⟩ (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl (fun _ => rfl) allocated
  have p1 := arenaMove (w := .sec1) key v rc ep call machine valid fp src raw rfl (off := 0) (by decide)
    ⟨0x1017e4,7,.rip 0x1fe815,64,.move (.reg 9)⟩ (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl)
    rfl rfl (fun _ => rfl) p0
  have p2 := arenaMove (w := .sec1) key v rc ep call machine valid fp src raw rfl (off := 8) (by decide)
    ⟨0x1017eb,7,.rip 0x1fe816,64,.move (.reg 0)⟩ (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl)
    rfl rfl (fun _ => rfl) p1
  have p3 := arenaMove (w := .sec1) key v rc ep call machine valid fp src raw rfl (off := 16) (by decide)
    ⟨0x1017f2,11,.rip 0x1fe813,64,.move (.imm 0)⟩ (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl)
    rfl rfl (fun _ => rfl) p2
  have p4 := arenaMove (w := .sec1) key v rc ep call machine valid fp src raw rfl (off := 24) (by decide)
    ⟨0x1017fd,11,.rip 0x1fe810,64,.move (.imm 1)⟩ (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl)
    rfl rfl (fun _ => rfl) p3
  exact arenaMove (w := .sec1) key v rc ep call machine valid fp src raw rfl (off := 32) (by decide)
    ⟨0x101808,11,.rip 0x1fe80d,64,.move (.imm 0)⟩ (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl)
    rfl rfl (fun _ => rfl) p4

/-- The measured ecdh prologue has initialized all five arena words and reached the argument-count check. -/
theorem ecdhInitializedRows {h e ret state initial input f g n m}
    (v : EntryView e.after initial) (rc : Reached installed h e.before)
    (ep : Endpoint installed h e.before state) (call : CryptoCall .p256 e ret)
    (entry : e.after.RIP.toNat = ecdhOp.entry) (machine : MachineReady initial)
    (valid : ecdhOp.valid initial input) (obs : ecdhOp.observed e.after input) (fp : Footprint v .p256)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after) :
    RegisterEffect.AtPC table (frame .ecdh e) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after 13 0x106808 GuardOp.live := by
  have key : (operation .ecdh).2.image ≠ .aesGcm := by decide
  have raw := valid.choose_spec
  obtain ⟨s,saved⟩ := P256.Proofs.EcdhWrapper.save_correct machine.1 machine.2 raw
  have allocated := StackPush.allocatedAt (w := .ecdh) (live := GuardOp.live) (depth := 504) key v rc ep call entry
    machine valid fp src saved.execution saved.rip saved.rsp
  have p0 := heapLengthLoad (w := .ecdh) key v rc ep call machine valid fp src raw obs.1.2.2.2
    ⟨0x1067d1,8,.sib 4 none 0 (.d32 512),64,0⟩ (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl (fun _ => rfl) allocated
  have p1 := arenaMove (w := .ecdh) key v rc ep call machine valid fp src raw rfl (off := 0) (by decide)
    ⟨0x1067d9,7,.rip 0x1f9820,64,.move (.reg 9)⟩ (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl)
    rfl rfl (fun _ => rfl) p0
  have p2 := arenaMove (w := .ecdh) key v rc ep call machine valid fp src raw rfl (off := 8) (by decide)
    ⟨0x1067e0,7,.rip 0x1f9821,64,.move (.reg 0)⟩ (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl)
    rfl rfl (fun _ => rfl) p1
  have p3 := arenaMove (w := .ecdh) key v rc ep call machine valid fp src raw rfl (off := 16) (by decide)
    ⟨0x1067e7,11,.rip 0x1f981e,64,.move (.imm 0)⟩ (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl)
    rfl rfl (fun _ => rfl) p2
  have p4 := arenaMove (w := .ecdh) key v rc ep call machine valid fp src raw rfl (off := 24) (by decide)
    ⟨0x1067f2,11,.rip 0x1f981b,64,.move (.imm 1)⟩ (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl)
    rfl rfl (fun _ => rfl) p3
  exact arenaMove (w := .ecdh) key v rc ep call machine valid fp src raw rfl (off := 32) (by decide)
    ⟨0x1067fd,11,.rip 0x1f9818,64,.move (.imm 0)⟩ (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl)
    rfl rfl (fun _ => rfl) p4

end ProvableZdr.Gate.CryptoBridge.P256Body
