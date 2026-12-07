import ProvableZdr.Gate.CryptoBridge.Walk.ReadBeLimbCall
import ProvableZdr.Gate.CryptoBridge.Walk.ReadBeMemcpy
import ProvableZdr.Gate.CryptoBridge.Walk.NestedRestores

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.Program
attribute [local instance] bodyBindings

/-- Execute the memcpy called by one decoder limb. Its one nonempty REP reads
eight watched input bytes and writes the decoder's local eight-byte scratch slot. -/
theorem readBeLimbCopy {w : Wrapper} (image : (operation w).2.image = .p256) {args : (operation w).1}
    {h e ret state initial f g n m before b tick t limb}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (entry : Advances (returnBoundary initial) before initial b) (past : before ≤ tick)
    (pre : P256.Proofs.ReadBe.Pre b (returnBoundary initial)) (input : v.Covers (registerRegion b .rdi 32))
    (contained : ∀ a, (Stack.region b 128).Contains a → p256Owned w e a)
    (base : P256At image v (tick+16) 0x11c930) (path : Advances (returnBoundary initial) tick initial t)
    (marks : P256.Proofs.ReadBe.LimbCopyPath b t (returnBoundary initial) limb) :
    P256At image v (tick+32) 0x119131 := by
  let key := p256Key image
  obtain ⟨c,toCallee,copy,calleeSP,returnWord,calleeSource,calleeDest,schedule⟩ := marks.callee
  have atCallee := path.trans toCallee
  have registered (site : CopySite) : CopyRepeat.CopyRepeatRow (keyBodyTable w key) site site.pc :=
    forWrapper image (fun body => CopyRepeat.CopyRepeatRow body site site.pc) (decoderCopyRow site)
  have p21 : P256At image v (tick+21) 0x11c940 :=
    RegisterEffect.Sequence.run (tick := tick+16) key v rc ep call machine valid fp src
      (forWrapper image (fun body => RegisterEffect.Sequence body 5 _ _ _ _) copyHeadRows) base
  have p22 : P256At image v (tick+22) 0x11c944 := p21.guard key v rc ep call machine valid fp src
    (forWrapper image (fun body => GuardOp.Registered body _ (.cmov64 2 8 2))
      (GuardOp.register rfl (by unfold GuardOp.CheckedOperands; decide) rfl rfl)) (fun _ => rfl)
  have head : P256At image v (tick+23) 0x11c947 := p22.step key v rc ep call machine valid fp src
    (forWrapper image (fun body => RegisterEffect.Registered body _ _ .keep) (by check_register_row)) (fun _ h => h)
  obtain ⟨start,run,_,ip,counter,_⟩ := schedule.headAt
  have zeroHead : P256At image v (tick+24) 0x11c949 :=
    CopyRepeat.copyPhasePrefix (tick := tick+23) (count := 0) key v rc ep call machine valid fp src
      .headBytes (registered _) head (atCallee.trans run) ip counter (by omega)
      (boundary_ne_program copy.outerBoundary (CopySite.inProgram _))
      (boundary_ne_program copy.outerBoundary (decoderCopyNextInProgram _))
      (by intro j hj; simp at hj) (by intro j hj; simp at hj)
  have words := RegisterEffect.Sequence.run (tick := tick+24) key v rc ep call machine valid fp src
    (forWrapper image (fun body => RegisterEffect.Sequence body 3 _ _ _ _) copyWordRows) zeroHead
  obtain ⟨word,toWord,st,ip,counter,bound⟩ := schedule.wordsAt
  have srcAddr : rsi.read word = b.regValue .rdi + BitVec.ofNat 64 (24-8*limb) := by
    change word.regValue .rsi = _
    rw [st.rsi,calleeSource,BitVec.add_zero]
  have dstAddr : rdi.read word = stackPtr b - 56 := by
    change word.regValue .rdi = _
    rw [st.rdi,calleeDest,P256.Proofs.ReadBe.frameBase_add16,BitVec.add_zero]
  have one : P256At image v (tick+28) 0x11c956 copyDeadFlags := by
    apply CopyRepeat.copyPhasePrefix (tick := tick+27) (count := 1) key v rc ep call machine valid fp src
      .words (registered _) words (atCallee.trans toWord) ip counter (CopySite.loopOfState .words copy st ip counter bound)
      (boundary_ne_program copy.outerBoundary (CopySite.inProgram _))
      (boundary_ne_program copy.outerBoundary (decoderCopyNextInProgram _))
    · intro j short
      change j < 8 at short
      rw [srcAddr]
      have watched := input ⟨24-8*limb+j,by change _ < 32; omega⟩
      simpa only [registerRegion,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.setWidth_eq,BitVec.add_assoc] using watched
    · intro j short
      change j < 8 at short
      rw [dstAddr]
      exact contained _ (stack_buffer_contains pre.stack (offset := 56) (len := 8) (by decide) (by decide)
        (memoryRegion_contains_add (stack_buffer_bounded pre.stack (offset := 56) (len := 8) (by decide) (by decide))
          (Nat.le_refl _) (Nat.le_refl _) short))
  have tail := RegisterEffect.Sequence.run (tick := tick+28) key v rc ep call machine valid fp src
    (forWrapper image (fun body => RegisterEffect.Sequence body 2 _ _ _ _) copyTailRows) one
  obtain ⟨last,toTail,_,ip,counter,_⟩ := schedule.tailAt
  have zeroTail : P256At image v (tick+31) 0x11c95e :=
    CopyRepeat.copyPhasePrefix (tick := tick+30) (count := 0) key v rc ep call machine valid fp src
      .tailBytes (registered _) tail (atCallee.trans toTail) ip counter (by omega)
      (boundary_ne_program copy.outerBoundary (CopySite.inProgram _))
      (boundary_ne_program copy.outerBoundary (decoderCopyNextInProgram _))
      (by intro j hj; simp at hj) (by intro j hj; simp at hj)
  obtain ⟨top,toRet,retState,_⟩ := schedule.retAt
  apply RegisterEffect.AtPC.returnWithin key v rc ep call machine valid fp src entry (by omega) pre.stack contained
    zeroTail (forWrapper image (fun body => ∃ row, body.lookup 0x11c95e = some row ∧ row.bytes = [0xc3]) ⟨_,rfl,rfl⟩)
    (depth := 80) _ (by decide) (by decide)
  intro r p k here
  have eq := RunResult.outOfFuel.inj (Option.some.inj (here.rawAdvances.1.symm.trans (atCallee.trans toRet)))
  rw [eq]
  refine ⟨?_,(retState.stackTop_eq copy (Nat.le_refl _)).trans returnWord⟩
  rw [retState.stackPtr_eq,calleeSP,P256.Proofs.ReadBe.frameBase,BitVec.sub_sub]
  rfl

end ProvableZdr.Gate.CryptoBridge.P256Body
