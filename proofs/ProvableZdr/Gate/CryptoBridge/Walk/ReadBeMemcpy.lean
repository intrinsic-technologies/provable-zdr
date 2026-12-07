import ProvableZdr.Gate.CryptoBridge.Walk.CopyRepeat
import ProvableZdr.Gate.CryptoBridge.Walk.CopyPhases
import ProvableZdr.Gate.CryptoBridge.Walk.ReadBeCopyRows
import ProvableZdr.Gate.Proof.Crypto.Hkdf.NestedReturn

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open Prelude P256.Proofs.Program
attribute [local instance] bodyBindings

theorem decoderCopyRow (site : CopySite) : CopyRepeat.CopyRepeatRow table site site.pc := by
  cases site <;> exact ⟨_,rfl,rfl,rfl,rfl⟩

theorem decoderCopyNextInProgram (site : CopySite) :
    P256.Spec.Program.Routines.InProgram (site.pc + BitVec.ofNat 64 site.length) := by
  cases site with
  | headBytes => exact inProgram_of_textOffset 0x1c949 (by decide)
  | words => exact inProgram_of_textOffset 0x1c956 (by decide)
  | tailBytes => exact inProgram_of_textOffset 0x1c95e (by decide)

/-- Each ReadBe limb copies one aligned qword. The two byte REP instructions
execute with count zero. The interior RET consumes the word at entry RSP − 304. -/
theorem readBe_limb_memcpy {h e ret state initial input b t tick limb f g n m}
    (v : EntryView e.after initial) (rc : Reached installed h e.before)
    (ep : Endpoint installed h e.before state) (call : CryptoCall .p256 e ret)
    (machine : MachineReady initial) (valid : secretOp.valid initial input) (fp : Footprint v .p256)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (base : SecretAt v (tick+16) 0x11c930) (path : Advances (returnBoundary initial) tick initial t)
    (rsp : stackPtr b = stackPtr initial - 224) (source : b.regValue .rdi = stackPtr initial - 144)
    (hk : limb < 4) (marks : P256.Proofs.ReadBe.LimbCopyPath b t (returnBoundary initial) limb)
    (returned : ∃ q, Advances (returnBoundary initial) 32 t q ∧ q.RIP = 0x119131 ∧
      stackPtr q = P256.Proofs.ReadBe.frameBase b) : SecretAt v (tick+32) 0x119131 := by
  have key : (operation .secretKey).2.image ≠ .aesGcm := by decide
  obtain ⟨c, toCallee, pre, calleeSP, returnWord, calleeSource, calleeDest, schedule⟩ := marks.callee
  have atCallee := path.trans toCallee
  have head := copyHeadPrefix v rc ep call machine valid fp src base
  obtain ⟨start, run, _, ip, counter, _⟩ := schedule.headAt
  have zeroHead : SecretAt v (tick+24) 0x11c949 :=
    CopyRepeat.copyPhasePrefix (tick := tick+23) (count := 0) key v rc ep call machine valid fp src
      .headBytes (decoderCopyRow _) head (atCallee.trans run) ip counter (by omega)
      (boundary_ne_program pre.outerBoundary (CopySite.inProgram _))
      (boundary_ne_program pre.outerBoundary (decoderCopyNextInProgram _))
      (by intro j hj; simp at hj) (by intro j hj; simp at hj)
  have words := RegisterEffect.Sequence.run (tick := tick+24) key v rc ep call machine valid fp src copyWordRows zeroHead
  obtain ⟨w, toWord, st, ip, counter, bound⟩ := schedule.wordsAt
  have stack := stackOfValid .secretKey valid
  have srcOffset : rsi.read w = stackPtr initial - BitVec.ofNat 64 (120+8*limb) := by
    change w.regValue .rsi = _
    rw [st.rsi, calleeSource, source]
    have casesLimb : limb = 0 ∨ limb = 1 ∨ limb = 2 ∨ limb = 3 := by omega
    rcases casesLimb with rfl | rfl | rfl | rfl <;> simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl
  have dstOffset : rdi.read w = stackPtr initial - 280 := by
    change w.regValue .rdi = _
    rw [st.rdi, calleeDest, P256.Proofs.ReadBe.frameBase_add16, rsp, BitVec.sub_sub]
    exact BitVec.add_zero _
  have fits : 120+8*limb ≤ Wrapper.secretKey.stackBudget := by change _ ≤ 560; omega
  have sourceBytes (j : Nat) (hj : j < 8) : v.watch (rsi.read w + BitVec.ofNat 64 j) := by
    rw [srcOffset]
    apply ScalarStore.watchFootprint fp src (keyResidentAtCall .secretKey v rc ep call fp)
    · have low := (stack_sub_readable stack fits (len := 8) (by omega)).low
      have small : (BitVec.ofNat 64 j).toNat = j := Nat.mod_eq_of_lt (by omega)
      rw [BitVec.toNat_add_of_lt (by rw [small]; omega), small]
      omega
    · exact stackBytesInside .secretKey v call stack fits (bytes := 8) (by omega) ⟨j,hj,rfl⟩
  have oneWord : SecretAt v (tick+28) 0x11c956 copyDeadFlags := by
    apply CopyRepeat.copyPhasePrefix (tick := tick+27) (count := 1) key v rc ep call machine valid fp src
      .words (decoderCopyRow _) words (atCallee.trans toWord) ip counter (CopySite.loopOfState .words pre st ip counter bound)
      (boundary_ne_program pre.outerBoundary (CopySite.inProgram _))
      (boundary_ne_program pre.outerBoundary (decoderCopyNextInProgram _))
    · exact sourceBytes
    · intro j hj
      rw [dstOffset]
      exact stackBytesInsideEntry (im := .p256) .secretKey v stack (offset := 280) (bytes := 8) (by decide) (by decide) ⟨j,hj,rfl⟩
  have tail := RegisterEffect.Sequence.run (tick := tick+28) key v rc ep call machine valid fp src copyTailRows oneWord
  obtain ⟨last, toTail, _, ip, counter, _⟩ := schedule.tailAt
  have zeroTail : SecretAt v (tick+31) 0x11c95e :=
    CopyRepeat.copyPhasePrefix (tick := tick+30) (count := 0) key v rc ep call machine valid fp src
      .tailBytes (decoderCopyRow _) tail (atCallee.trans toTail) ip counter (by omega)
      (boundary_ne_program pre.outerBoundary (CopySite.inProgram _))
      (boundary_ne_program pre.outerBoundary (decoderCopyNextInProgram _))
      (by intro j hj; simp at hj) (by intro j hj; simp at hj)
  obtain ⟨top, toRet, retState, ipRet⟩ := schedule.retAt
  have retPath : Advances (returnBoundary initial) (tick+31) initial top := atCallee.trans toRet
  have sp : stackPtr top = stackPtr initial - 304 := by
    rw [retState.stackPtr_eq, calleeSP, P256.Proofs.ReadBe.frameBase, rsp, BitVec.sub_sub, BitVec.sub_sub]
    rfl
  have located : StackPush.Located table _ _ _ _ _ _ (tick+31) GuardOp.live 0x11c95e (296+8) :=
    ⟨zeroTail.paired,fun here => by
      have eq := RunResult.outOfFuel.inj (Option.some.inj (here.rawAdvances.1.symm.trans retPath))
      rw [eq]
      exact ⟨ipRet,sp⟩⟩
  obtain ⟨q, afterRet, next, recovered⟩ := returned
  have finished := HkdfRows.nestedReturn (depth := 296) key v rc ep call machine valid fp src located
    (by decide) ⟨_,rfl,rfl⟩ (fun here => by
      have eq := RunResult.outOfFuel.inj (Option.some.inj (here.rawAdvances.1.symm.trans retPath))
      rw [eq, retState.stackTop_eq pre (Nat.le_refl _)]
      change (stackTop c).toNat < 2^32
      rw [returnWord]
      decide) (path.trans afterRet) next (by rw [recovered, P256.Proofs.ReadBe.frameBase, rsp, BitVec.sub_sub]; rfl)
  exact ⟨finished.paired,fun here => (finished.position here).1⟩

end ProvableZdr.Gate.CryptoBridge.P256Body
