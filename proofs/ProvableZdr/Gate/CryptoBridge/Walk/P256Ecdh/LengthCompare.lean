import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.CopySites
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Forms
import ProvableZdr.Gate.CryptoBridge.Walk.StackRow
import P256.Proofs.EcdhWrapper.Peer.Result.Flag
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Guards
import ProvableZdr.Gate.CryptoBridge.Walk.StackLoad
import ProvableZdr.Gate.CryptoBridge.Walk.StackOffsetStore

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Prelude Spec Spec.Gate X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.Bridge
open P256.Spec.Program P256.Spec.Program.Routines P256.Proofs.Program P256.Proofs.EcdhWrapper
attribute [local instance] bodyBindings


open InverseWalk (Window ScalarRow Address Flags)
open scoped InverseWalk

private abbrev lengthSlot : ScalarLoad := ⟨0x1069f6,8,.abs (some 1) 3 0x202680,64,5⟩

private def lengthCmp {σ} [PhysicalMemory σ] (s : X86.State σ) : Effect :=
  { rip := 0x1069fe, flags := some (.ofStatusFlags (cmpSpec (s.regValue .rbp)
      (memLoad s.external (lengthSlot.addr s) 64))) }

private abbrev lengthWindow : Window := ⟨.read,.operand lengthSlot.mode (lengthSlot.pc+8),8⟩

private theorem lengthRow : ScalarRow table 0x1069f6 lengthWindow .none .tested lengthCmp := by
  apply ScalarRow.ofMatched (proc := lengthCmp) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word _
    change memLoad r.external (lengthSlot.addr r) 64 = memLoad k.external (lengthSlot.addr k) 64 at word
    have rbp : r.regValue .rbp = k.regValue .rbp := congrArg (fun g => g[Syntax.Reg.rbp.fin]) regs
    constructor
    · rfl
    · rfl
    · intro fl _
      have same : lengthCmp r = lengthCmp k := by unfold lengthCmp; rw [rbp,word]
      rw [← same]
      cases fl <;> exact ⟨_,rfl,rfl⟩
  · intro r
    apply Window.checkWrites
    trivial

section
variable {h e ret state initial args f g n m}
variable (v : EntryView e.after initial) (rc : Reached installed h e.before)
  (ep : Endpoint installed h e.before state) (call : CryptoCall .p256 e ret)
  (machine : MachineReady initial) (valid : ecdhOp.valid initial args) (fp : Footprint v .p256)
  (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)

include v rc ep call machine valid fp src in
/-- Compare the peer length with the binary's read-only table entry for SEC1 tag 4. -/
theorem ecdh_length_compare {tick live}
    (base : EcdhAt v tick 0x1069f6 live)
    (tag : ∀ {r p k}, EcdhReach v tick r p k → r.regValue .rcx = 4) :
    EcdhAt v (tick+1) 0x1069fe := by
  have key : (operation .ecdh).2.image ≠ .aesGcm := by decide
  have bare : MemReadable initial 0x2026a0 8 := by
    refine ⟨by decide,fun j hj => ?_⟩
    rw [valid.choose_spec.programLoaded _ _ (ecdhTagFourLengthBytes ⟨j,hj⟩)]
    rfl
  apply base.advance src
  intro r p k here i
  obtain ⟨_,_,_,_,cur⟩ := here.cursor src
  have ip : k.RIP = 0x1069f6 := cur.fullCPU.rip.symm.trans (base.rip here)
  have address : lengthSlot.addr r = 0x2026a0 := by
    change (r.regValue .rcx <<< 3) + 0x202680 = _
    rw [tag here]
    rfl
  have rd : MemReadable r (lengthSlot.addr r) 8 := address ▸ readable_of_grow bare (fun a => (here.backed a).1)
  have watch : ∀ j < 8, v.watch (lengthSlot.addr r + BitVec.ofNat 64 j) := by
    intro j hj
    rw [address]
    apply fp.ram
    · exact (show ∀ j : Fin 8, ((0x2026a0 : BitVec 64)+BitVec.ofNat 64 j.val).toNat < 2^32 by decide) ⟨j,hj⟩
    · exact .inr ((show ∀ j : Fin 8, 0x3000 ≤ ((0x2026a0 : BitVec 64)+BitVec.ofNat 64 j.val).toNat by decide) ⟨j,hj⟩)
    · exact bare.mem j hj
  have ready := base.paired.2 here
  have prepared : lengthWindow.Prepared (w := .ecdh) v r := ⟨rd,watch,by simp [lengthWindow]⟩
  obtain ⟨t,q,u,own,after,held⟩ := lengthRow.run (w := .ecdh) rfl v rc ep call machine valid fp src here
    (base.rip here) ⟨ready.ram,ready.shadow,ready.kernel,fun _ h => h.elim,fun _ h => h.elim⟩ prepared i
  exact ⟨t,q,u,own,after,held.rip⟩

end
end ProvableZdr.Gate.CryptoBridge.P256Body
