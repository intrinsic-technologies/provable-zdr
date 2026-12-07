import ProvableZdr.Gate.Proof.Crypto.Hkdf.FillPhases
import ProvableZdr.Gate.Proof.Crypto.Hkdf.CopyRegisters
import ProvableZdr.Gate.Proof.Crypto.Hkdf.NestedReturn

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs
open Hkdf.Proofs Hkdf.Spec.Program Hkdf.Proofs.Common.Machine Spec Spec.Gate
open Hkdf.Proofs.Common.Memory Hkdf.Proofs.Common.Memory.Fill
attribute [local instance] bodyBindings

private abbrev frame (w : Wrapper) (e : Edge) := w.writeFootprint ((operation w).2.image.output e.after)
  (stackPtr e.after).toNat (stackPtr e.after).toNat

private abbrev noFlags : StatusFlag → Prop := fun _ => False

private theorem toCompare : RegisterEffect.Sequence HkdfBody.table 9 0x2000dd10 GuardOp.live 0x2000dd32 GuardOp.live := by
  apply RegisterEffect.Sequence.cons (action := .keep) (target := 0x2000dd13) (after := GuardOp.live) (by check_register_row)
    (fun _ h => h)
  apply RegisterEffect.Sequence.cons (action := .keep) (target := 0x2000dd16) (after := GuardOp.live) (by check_register_row)
    (fun _ h => h)
  apply RegisterEffect.Sequence.cons (action := .keep) (target := 0x2000dd1a) (after := GuardOp.live) (by check_register_row)
    (fun _ h => h)
  apply RegisterEffect.Sequence.cons (action := .keep) (target := 0x2000dd24) (after := GuardOp.live) (by check_register_row)
    (fun _ h => h)
  apply RegisterEffect.Sequence.cons (action := (.write noFlags)) (target := 0x2000dd28) (after := noFlags) (by check_register_row)
    (fun _ h => h)
  apply RegisterEffect.Sequence.cons (action := .keep) (target := 0x2000dd2a) (after := noFlags) (by check_register_row)
    (fun _ h => h)
  apply RegisterEffect.Sequence.cons (action := (.write noFlags)) (target := 0x2000dd2c) (after := noFlags) (by check_register_row)
    (fun _ h => h)
  apply RegisterEffect.Sequence.cons (action := (.write noFlags)) (target := 0x2000dd2f) (after := noFlags) (by check_register_row)
    (fun _ h => h)
  apply RegisterEffect.Sequence.cons (action := (.write (fun _ => True))) (target := 0x2000dd32) (after := GuardOp.live) (by check_register_row)
    (fun _ _ => trivial)
  exact .stop

private theorem afterSelect : RegisterEffect.Sequence HkdfBody.table 4 0x2000dd36 GuardOp.live 0x2000dd44 GuardOp.live := by
  apply RegisterEffect.Sequence.cons (action := (.write noFlags)) (target := 0x2000dd39) (after := noFlags) (by check_register_row)
    (fun _ h => h)
  apply RegisterEffect.Sequence.cons (action := .keep) (target := 0x2000dd3c) (after := noFlags) (by check_register_row)
    (fun _ h => h)
  apply RegisterEffect.Sequence.cons (action := (.write noFlags)) (target := 0x2000dd40) (after := noFlags) (by check_register_row)
    (fun _ h => h)
  apply RegisterEffect.Sequence.cons (action := .write GuardOp.live) (target := 0x2000dd44) (after := GuardOp.live) _ (fun _ h => h)
  · exact .stop
  · apply RegisterEffect.register rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) _ (fun _ => rfl) rfl
    intro r
    refine ⟨_,rfl,?_⟩
    intro f hf
    cases f <;> first | rfl | exact (hf rfl).elim

/-- Pair the complete zero-fill call, including its alignment CMOV, repeated stores and nested return. -/
theorem memsetPrefix {w h e ret state initial f g n m entry depth fill size reserve} {args : (operation w).1}
    (key : (operation w).2.image ≠ .aesGcm) (image : (operation w).2.image = .hkdf)
    (v : EntryView e.after initial) (dep : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (pre : CalleePre fill (returnBoundary initial) 0x2000dd10 0 size reserve)
    (zero : (fill.regValue .rsi).setWidth 32 = 0) (length : fill.regValue .rdx = BitVec.ofNat 64 size) (low : size < 2^32)
    (entered : Advances (returnBoundary initial) entry initial fill)
    (stack : stackPtr fill = stackPtr initial - BitVec.ofNat 64 (depth+8)) (stackFit : depth+8 ≤ w.stackBudget)
    (dest : ∀ a, (Component.mem (rdi.read fill) size).Covers a → frame w e a.toNat)
    (called : StackPush.Located (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch initial
      (runnerRAM v) e.after entry GuardOp.live 0x2000dd10 (depth+8)) :
    StackPush.Located (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch initial (runnerRAM v) e.after
      (entry+Common.Memory.memsetSteps fill size) GuardOp.live (returnBoundary fill).rip depth := by
  let atPC := RegisterEffect.AtPC (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch initial (runnerRAM v) e.after
  have before : RegisterEffect.Sequence (keyBodyTable w key) 9 0x2000dd10 GuardOp.live 0x2000dd32 GuardOp.live := by
    cases w <;> first | exact toCompare | contradiction
  have cmov : GuardOp.Registered (keyBodyTable w key) 0x2000dd32 (.cmov64 2 1 8) := by
    cases w <;> first | exact GuardOp.register rfl (by unfold GuardOp.CheckedOperands; decide) rfl rfl | contradiction
  have tailSetup : RegisterEffect.Sequence (keyBodyTable w key) 4 0x2000dd36 GuardOp.live 0x2000dd44 GuardOp.live := by
    cases w <;> first | exact afterSelect | contradiction
  have first := before.run key v dep ep call machine valid fp src (tick := entry)
    ⟨called.paired,fun h => (called.position h).1⟩
  have selected := cmovBelowAt key v dep ep call machine valid fp src first cmov
  have beginAt := tailSetup.run key v dep ep call machine valid fp src selected
  have phase (site : FillPhase) (atSite : atPC (entry+site.tick fill size) site.pc GuardOp.live) :=
    fillPhasePrefix key image v dep ep call machine valid fp src site pre zero length low entered dest atSite
  have head := phase .head (by
    simp only [atPC,FillPhase.tick,FillPhase.pc]
    simp only [Nat.add_assoc,Nat.reduceAdd] at beginAt
    exact beginAt)
  have wordMove : RegisterEffect.Registered (keyBodyTable w key) 0x2000dd46 0x2000dd49 .keep := by
    cases w <;> first | check_register_row | contradiction
  have wordsAt := RegisterEffect.AtPC.step key v dep ep call machine valid fp src head wordMove (after := GuardOp.live) (fun _ h => h)
  have words := phase .words (by
    simp only [atPC,FillPhase.tick,FillPhase.pc,Nat.add_assoc]
    simp only [FillPhase.tick,FillPhase.count,Nat.add_assoc] at wordsAt
    exact wordsAt)
  have tailMove : RegisterEffect.Registered (keyBodyTable w key) 0x2000dd4c 0x2000dd4f .keep := by
    cases w <;> first | check_register_row | contradiction
  have tailAt := RegisterEffect.AtPC.step key v dep ep call machine valid fp src words tailMove (after := GuardOp.live) (fun _ h => h)
  have tail := phase .tail (by
    simp only [atPC,FillPhase.tick,FillPhase.pc,Nat.add_assoc]
    simp only [FillPhase.tick,FillPhase.count,Nat.add_assoc] at tailAt
    exact tailAt)
  have resultMove : RegisterEffect.Registered (keyBodyTable w key) 0x2000dd51 0x2000dd54 .keep := by
    cases w <;> first | check_register_row | contradiction
  have last := RegisterEffect.AtPC.step key v dep ep call machine valid fp src tail resultMove (after := GuardOp.live) (fun _ h => h)
  let endTick := memsetSteps fill size - 1
  have card : endTick+1 = memsetSteps fill size := by simp [endTick,memsetSteps]
  have retPC : atPC (entry+endTick) 0x2000dd54 GuardOp.live := by
    simp only [atPC,endTick,memsetSteps,Nat.add_assoc,Nat.reduceAdd]
    simp only [FillPhase.tick,FillPhase.count,Nat.add_assoc] at last
    exact last
  obtain ⟨z,beforeRet,_,stateZ⟩ := (memset_zero_with_ticks pre zero length low).2.2.2.2
  have pathZ := entered.trans beforeRet
  obtain ⟨returned,elapsed,result,_,_⟩ := (memset_zero_with_ticks pre zero length low).1
  have oldSP : stackPtr fill = stackPtr initial - BitVec.ofNat 64 (depth+8) := stack
  have outSP : stackPtr returned = stackPtr initial - BitVec.ofNat 64 depth := by
    have sp : stackPtr returned = stackPtr fill + 8 := result.rsp
    rw [sp,oldSP,BitVec.ofNat_add,← BitVec.sub_sub]
    exact BitVec.sub_add_cancel _ (8 : BitVec 64)
  have retAt : StackPush.Located (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch initial
      (runnerRAM v) e.after (entry+endTick) GuardOp.live 0x2000dd54 (depth+8) := by
    refine ⟨retPC.paired,?_⟩
    intro r p k here
    have ip := retPC.rip here
    cases Option.some.inj (here.rawAdvances.1.symm.trans pathZ)
    exact ⟨ip,stateZ.stackPtr_eq.trans oldSP⟩
  have retRow : ∃ row, (keyBodyTable w key).lookup 0x2000dd54 = some row ∧ row.bytes = [0xc3] := by
    cases w <;> first | exact ⟨_,rfl,rfl⟩ | contradiction
  have past := nestedReturn key v dep ep call machine valid fp src retAt stackFit retRow (by
    intro r p k here
    cases Option.some.inj (here.rawAdvances.1.symm.trans pathZ)
    rw [stateZ.stackTop_eq pre (Nat.le_refl _)]
    exact Common.Memory.Copy.inProgram_low pre.returnInProgram) (by
      rw [Nat.add_assoc,card]; exact entered.trans elapsed) result.rip outSP
  rw [Nat.add_assoc,card] at past
  exact past

end ProvableZdr.Gate.Proof.Crypto.HkdfRows
