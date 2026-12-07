import ProvableZdr.Gate.CryptoBridge.Walk.ReadBeLimbCopy

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Spec P256.Proofs.Program
attribute [local instance] bodyBindings

/-- Pair head, word and tail copies for any destination alignment. All three
REP bounds are taken from the selected callee's physical copy schedule. -/
theorem copySchedulePrefix {w : Wrapper} (image : (operation w).2.image = .p256) {args : (operation w).1}
    {h e ret state initial f g n m tick c bytes reserve head words tail live}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (entry : Advances (returnBoundary initial) tick initial c)
    (base : P256At image v tick 0x11c930 live)
    (pre : CalleePre c (returnBoundary initial) 0x11c930 bytes bytes reserve)
    (plan : CopySchedule c (returnBoundary initial) bytes head words tail)
    (input : ∀ j < bytes, v.watch (c.regValue .rsi + BitVec.ofNat 64 j))
    (output : ∀ j < bytes, p256Owned w e (c.regValue .rdi + BitVec.ofNat 64 j).toNat) :
    P256At image v (tick + CopySchedule.retTick head words tail) 0x11c95e := by
  let key := p256Key image
  have phase (site : CopySite) {before used count t live}
      (atSite : P256At image v (tick+before) site.pc live)
      (path : Advances (returnBoundary initial) before c t) (st : Copy.CopyState c t used)
      (ip : t.RIP = site.pc) (cx : rcx.read t = BitVec.ofNat 64 count)
      (fit : used + site.width*count ≤ bytes) :
      P256At image v (tick+before+max count 1) (site.pc + BitVec.ofNat 64 site.length) live := by
    apply CopyRepeat.copyPhasePrefix key v rc ep call machine valid fp src site
      (forWrapper image (fun body => CopyRepeat.CopyRepeatRow body site site.pc) (decoderCopyRow site))
      atSite (entry.trans path) ip cx (site.loopOfState pre st ip cx fit)
      (boundary_ne_program pre.outerBoundary site.inProgram)
      (boundary_ne_program pre.outerBoundary (decoderCopyNextInProgram site))
    · intro j hj
      change v.watch (t.regValue .rsi + BitVec.ofNat 64 j)
      rw [st.rsi]
      simpa only [BitVec.ofNat_add,BitVec.add_assoc] using input (used+j) (by omega)
    · intro j hj
      change p256Owned w e (t.regValue .rdi + BitVec.ofNat 64 j).toNat
      rw [st.rdi]
      simpa only [BitVec.ofNat_add,BitVec.add_assoc] using output (used+j) (by omega)
  have setup : P256At image v (tick+5) 0x11c940 :=
    RegisterEffect.Sequence.run key v rc ep call machine valid fp src
      (forWrapper image (fun t => RegisterEffect.Sequence t 5 _ _ _ _) (copyHeadRowsFrom live)) base
  have selected : P256At image v (tick+6) 0x11c944 := setup.guard key v rc ep call machine valid fp src
    (forWrapper image (fun t => GuardOp.Registered t _ (.cmov64 2 8 2))
      (GuardOp.register rfl (by unfold GuardOp.CheckedOperands; decide) rfl rfl)) (fun _ => rfl)
  have first : P256At image v (tick+7) 0x11c947 := selected.step key v rc ep call machine valid fp src
    (forWrapper image (fun t => RegisterEffect.Registered t _ _ .keep) (by check_register_row)) (fun _ h => h)
  obtain ⟨a,runA,stA,ipA,cxA,fitA⟩ := plan.headAt
  have afterHead := phase .headBytes first runA stA ipA cxA fitA
  have bulk : P256At image v (tick + CopySchedule.wordTick head) 0x11c953 copyDeadFlags := by
    simpa only [CopySchedule.wordTick,Nat.add_assoc] using
      RegisterEffect.Sequence.run key v rc ep call machine valid fp src
        (forWrapper image (fun t => RegisterEffect.Sequence t 3 _ _ _ _) copyWordRows) afterHead
  obtain ⟨b,runB,stB,ipB,cxB,fitB⟩ := plan.wordsAt
  have afterWords := phase .words bulk runB stB ipB cxB fitB
  have last : P256At image v (tick + CopySchedule.tailTick head words) 0x11c95c := by
    simpa only [CopySchedule.tailTick,Nat.add_assoc] using
      RegisterEffect.Sequence.run key v rc ep call machine valid fp src
        (forWrapper image (fun t => RegisterEffect.Sequence t 2 _ _ _ _) copyTailRows) afterWords
  obtain ⟨d,runD,stD,ipD,cxD,fitD⟩ := plan.tailAt
  have tailPC : CopySite.tailBytes.pc + BitVec.ofNat 64 CopySite.tailBytes.length = 0x11c95e := by
    decide +kernel
  rw [← tailPC]
  simpa only [CopySchedule.retTick,Nat.add_assoc] using phase .tailBytes last runD stD ipD cxD fitD

end ProvableZdr.Gate.CryptoBridge.P256Body
