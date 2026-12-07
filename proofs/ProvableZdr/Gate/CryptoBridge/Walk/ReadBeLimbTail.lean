import ProvableZdr.Gate.CryptoBridge.Walk.ReadBeLimb

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open Prelude P256.Proofs.Program
attribute [local instance] bodyBindings

private abbrev loadWord : ScalarLoad := ⟨0x119131,5,.sib 4 none 0 (.d8 16),64,0⟩
private abbrev storeWord : ScalarStore := ⟨0x119139,4,.sib 14 (some 15) 0 .none,64,.move (.reg 0)⟩

theorem readBeTailCounters :
    RegisterEffect.Sequence table 4 0x11913d GuardOp.live 0x11914c GuardOp.live := by
  apply RegisterEffect.Sequence.cons (target := 0x119141) (after := GuardOp.live) (action := .write (fun _ => True))
    (by check_register_row) (fun _ _ => trivial)
  apply RegisterEffect.Sequence.cons (target := 0x119145) (after := GuardOp.live) (action := .write (fun _ => True))
    (by check_register_row) (fun _ _ => trivial)
  apply RegisterEffect.Sequence.cons (target := 0x119149) (after := GuardOp.live) (action := .write (fun _ => True))
    (by check_register_row) (fun _ _ => trivial)
  exact .cons (action := .write (fun _ => True)) (by check_register_row) (fun _ _ => trivial) .stop

/-- Read back the copied word, byte-swap it, and store it at the indexed
decoder output slot. Compare the updated limb index before following the branch. -/
theorem readBe_limb_tail {h e ret state initial input b t u tick limb f g n m}
    (v : EntryView e.after initial) (rc : Reached installed h e.before)
    (ep : Endpoint installed h e.before state) (call : CryptoCall .p256 e ret)
    (machine : MachineReady initial) (valid : secretOp.valid initial input) (fp : Footprint v .p256)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (base : SecretAt v (tick+32) 0x119131) (path : Advances (returnBoundary initial) tick initial t)
    (rsp : stackPtr b = stackPtr initial - 224) (out : b.regValue .rdx = stackPtr initial - 176) (hk : limb < 4)
    (returned : ∃ c, Advances (returnBoundary initial) 32 t c ∧ c.RIP = 0x119131 ∧ stackPtr c = P256.Proofs.ReadBe.frameBase b)
    (store : ∃ c, Advances (returnBoundary initial) 34 t c ∧ c.RIP = 0x119139 ∧
      c.regValue .r14 + c.regValue .r15 = b.regValue .rdx + BitVec.ofNat 64 (8*limb))
    (toEnd : Advances (returnBoundary initial) 40 t u) (doneState : P256.Proofs.ReadBe.LoopState b u input (limb+1)) :
    SecretAt v (tick+40) (if limb+1 < 4 then 0x11914e else 0x119170) := by
  have key : (operation .secretKey).2.image ≠ .aesGcm := by decide
  have loaded : SecretAt v (tick+33) 0x119136 := by
    apply RegisterEffect.AtPC.stackLoad key v rc ep call machine valid fp src loadWord base
      (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) (offset := 280) _ (by decide) (by decide)
    obtain ⟨c, run, _, sp⟩ := returned
    refine ⟨c, path.trans run, ?_⟩
    change stackPtr c + 16 = _
    rw [sp, P256.Proofs.ReadBe.frameBase_add16, rsp, BitVec.sub_sub]
    rfl
  have swapped : SecretAt v (tick+34) 0x119139 := loaded.step key v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  have casesLimb : limb = 0 ∨ limb = 1 ∨ limb = 2 ∨ limb = 3 := by omega
  have stored : SecretAt v (tick+35) 0x11913d := by
    apply RegisterEffect.AtPC.stackMove64 key v rc ep call machine valid fp src storeWord swapped
      (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) rfl rfl (offset := 176 - 8*limb)
    · obtain ⟨c, run, _, addr⟩ := store
      refine ⟨c, path.trans run, ?_⟩
      change c.regValue .r14 + (c.regValue .r15 <<< (0 : Nat)) + 0 = _
      rw [BitVec.shiftLeft_zero]
      rw [show c.regValue .r14 + c.regValue .r15 + 0 = c.regValue .r14 + c.regValue .r15 from BitVec.add_zero _, addr, out]
      rcases casesLimb with rfl | rfl | rfl | rfl <;> simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl
    · obtain ⟨_, raw⟩ := valid
      exact fun a hit inTable => call_stack_avoids raw a hit (.inr inTable)
    · change 176 - 8*limb ≤ 560
      omega
    · rcases casesLimb with rfl | rfl | rfl | rfl <;> decide
  have counted := RegisterEffect.Sequence.run (tick := tick+35) key v rc ep call machine valid fp src readBeTailCounters stored
  exact counted.guardTo key v rc ep call machine valid fp src (op := .branch (.conditional 4) 2 0x22)
    (GuardOp.register rfl ⟨by decide,by decide⟩ rfl rfl) ⟨u,path.trans toEnd,doneState.rip⟩

end ProvableZdr.Gate.CryptoBridge.P256Body
