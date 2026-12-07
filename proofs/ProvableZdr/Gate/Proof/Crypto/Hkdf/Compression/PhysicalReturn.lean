import Hkdf.Proofs.Common.SHA256.Return.Epilogue
import ProvableZdr.Gate.Proof.Crypto.Hkdf.NestedReturn
import ProvableZdr.Gate.CryptoBridge.Walk.RegisterSequence

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows.Compression
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs
open Hkdf.Proofs.Common.SHA256 Hkdf.Spec.Program Hkdf.Proofs.Common.Machine Spec Spec.Gate
attribute [local instance] bodyBindings

private abbrev frame (w : Wrapper) (e : Edge) := w.writeFootprint ((operation w).2.image.output e.after)
  (stackPtr e.after).toNat (stackPtr e.after).toNat

private theorem returnRows {w} (key : (operation w).2.image ≠ .aesGcm) (image : (operation w).2.image = .hkdf) :
    let tab := keyBodyTable w key
    RegisterEffect.Registered tab 0x2000bdc7 0x2000bdce (.write (fun _ => True)) ∧
    StackPop.Registered tab 0x2000bdce 1 3 ∧ StackPop.Registered tab 0x2000bdcf 2 12 ∧
    StackPop.Registered tab 0x2000bdd1 2 13 ∧ StackPop.Registered tab 0x2000bdd3 2 14 ∧
    StackPop.Registered tab 0x2000bdd5 2 15 ∧ StackPop.Registered tab 0x2000bdd7 1 5 ∧
    ∃ row, tab.lookup 0x2000bdd8 = some row ∧ row.bytes = [0xc3] := by
  cases w <;> try contradiction
  all_goals exact ⟨by check_register_row, StackRow.register rfl rfl rfl, StackRow.register rfl rfl rfl,
    StackRow.register rfl rfl rfl, StackRow.register rfl rfl rfl, StackRow.register rfl rfl rfl,
    StackRow.register rfl rfl rfl,_,rfl,rfl⟩

/-- Deallocate the SHA frame, restore six GPRs and return to the continuation
stored by this invocation, with the same post-return ready states for every peer schedule. -/
theorem physicalReturn {w h e ret state initial f g n m callee tick iv bytes count depth s} {args : (operation w).1}
    (key : (operation w).2.image ≠ .aesGcm) (image : (operation w).2.image = .hkdf)
    (v : EntryView e.after initial) (dep : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (pre : CompressionPre callee (returnBoundary initial) iv bytes count) (st : FrameState callee s)
    (sp : stackPtr callee = stackPtr initial - BitVec.ofNat 64 (depth+8)) (fit : depth+56 ≤ w.stackBudget)
    (path : Advances (returnBoundary initial) tick initial s) (ip : s.RIP = 0x2000bdc7)
    (fromEntry : ∃ n, Advances (returnBoundary initial) n callee s)
    (base : PairedPrefix (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after tick GuardOp.live) :
    ∃ t, Advances (returnBoundary initial) 8 s t ∧ CalleeResult callee t (returnBoundary initial) 32 336 ∧
      t.external = s.external ∧ StackPush.Located (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch
        initial (runnerRAM v) e.after (tick+8) GuardOp.live (returnBoundary callee).rip depth := by
  obtain ⟨add,bx,r12,r13,r14,r15,bp,retRow⟩ := returnRows key image
  obtain ⟨sites,t,steps,result,mem⟩ := compression_epilogue_observed pre st fromEntry ip
  have start : RegisterEffect.AtPC (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch initial
      (runnerRAM v) e.after tick 0x2000bdc7 GuardOp.live := by
    refine ⟨base,?_⟩
    intro r p k here
    cases Option.some.inj (here.rawAdvances.1.symm.trans path)
    exact ip
  have release := start.step key v dep ep call machine valid fp src add (after := GuardOp.live) (fun _ _ => trivial)
  have pop1 : StackPush.Located (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch initial
      (runnerRAM v) e.after (tick+1) GuardOp.live 0x2000bdce (depth+56) := by
    refine ⟨release.paired,?_⟩
    intro r p k here
    obtain ⟨u,one,_,held⟩ := (add_r64_imm32_effect_step 0x2000bdc7 0x48 0xc4 288
      (by simp [RexWPrefix]) (by decide) (by decide)).advances (supportedMachine_readyToStep st.machine)
      (programText_slice (programLoaded_codeIn st.loaded) 0xbdc7 _ (by decide) (by decide +kernel)) ip
      (boundary_ne_program pre.outerBoundary (inProgram_of_textOffset 0xbdce (by decide)))
    cases Option.some.inj (here.rawAdvances.1.symm.trans (path.trans one))
    have rsp : stackPtr r = stackPtr s + 288 := held.writes
    refine ⟨release.rip here,?_⟩
    rw [rsp,st.rsp,sp,BitVec.ofNat_add,BitVec.ofNat_add]
    simp only [BitVec.sub_eq_add_neg,BitVec.neg_add,BitVec.add_assoc]
    rfl
  have p1 := popLocated key v dep ep call machine valid fp src (depth := depth+48) pop1 bx fit
  have p2 := popLocated key v dep ep call machine valid fp src (depth := depth+40) p1 r12 (by omega)
  have p3 := popLocated key v dep ep call machine valid fp src (depth := depth+32) p2 r13 (by omega)
  have p4 := popLocated key v dep ep call machine valid fp src (depth := depth+24) p3 r14 (by omega)
  have p5 := popLocated key v dep ep call machine valid fp src (depth := depth+16) p4 r15 (by omega)
  have p6 := popLocated key v dep ep call machine valid fp src (depth := depth+8) p5 bp (by omega)
  refine ⟨t,steps,result,mem,?_⟩
  refine nestedReturn key v dep ep call machine valid fp src p6 (by omega) retRow ?_ (path.trans steps) result.rip ?_
  · intro r p k here
    have atRet := here.blockObservation path (sites ⟨7,by decide⟩)
    exact inProgram_low (atRet.2.2.2 rfl)
  · change stackPtr t = _
    have returned : stackPtr t = stackPtr callee + 8 := result.rsp
    rw [returned,sp,BitVec.ofNat_add,← BitVec.sub_sub]
    exact BitVec.sub_add_cancel _ (8 : BitVec 64)

end ProvableZdr.Gate.Proof.Crypto.HkdfRows.Compression
