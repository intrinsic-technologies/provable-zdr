import ProvableZdr.Gate.Proof.Crypto.Hkdf.CopyPhaseStep
import ProvableZdr.Gate.Proof.Crypto.Hkdf.CopyRegisters
import ProvableZdr.Gate.Proof.Crypto.Hkdf.MemcpyPhases
import ProvableZdr.Gate.Proof.Crypto.Hkdf.NestedReturn

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs
open Hkdf.Proofs Hkdf.Spec.Program Hkdf.Proofs.Common.Machine Spec Spec.Gate
open CryptoBridge.P256Body (CopySite)
attribute [local instance] bodyBindings

private abbrev frame (w : Wrapper) (e : Edge) := w.writeFootprint ((operation w).2.image.output e.after)
  (stackPtr e.after).toNat (stackPtr e.after).toNat

/-- Pair a complete HKDF memcpy for its actual byte count, source,
destination and saved return address. The destination alignment determines
the exact head, bulk and tail counts. -/
theorem memcpyPrefix {w h e ret state initial f g n m entry depth copy size reserve} {args : (operation w).1}
    (key : (operation w).2.image ≠ .aesGcm) (image : (operation w).2.image = .hkdf)
    (v : EntryView e.after initial) (dep : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (pre : CalleePre copy (returnBoundary initial) 0x2000dd60 size size reserve)
    (length : copy.regValue .rdx = BitVec.ofNat 64 size) (low : size < 2^32)
    (entered : Advances (returnBoundary initial) entry initial copy)
    (stack : stackPtr copy = stackPtr initial - BitVec.ofNat 64 (depth+8)) (stackFit : depth+8 ≤ w.stackBudget)
    (source : ∀ j < size, v.watch (rsi.read copy + BitVec.ofNat 64 j))
    (dest : ∀ a, (Component.mem (rdi.read copy) size).Covers a → frame w e a.toNat)
    (called : StackPush.Located (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch initial
      (runnerRAM v) e.after entry GuardOp.live 0x2000dd60 (depth+8)) :
    StackPush.Located (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch initial (runnerRAM v) e.after
      (entry+Common.Memory.memcpySteps copy size) GuardOp.live (returnBoundary copy).rip depth := by
  let progress (site : CopySite) := copyPhaseTick site copy size
  let count (site : CopySite) := site.iterations copy size
  let atPC := RegisterEffect.AtPC (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch initial
    (runnerRAM v) e.after
  have phase (site : CopySite) {live} (atSite : atPC (entry + progress site) (copyPC site) live) :
      atPC (entry+progress site+max (count site) 1) (copyPC site + BitVec.ofNat 64 site.length) live := by
    have reg : CopyRepeatRow (keyBodyTable w key) site := by cases w <;> first | exact copyRepeatRow site | contradiction
    obtain ⟨start,run,inv,ip,counter,bound,loop⟩ := memcpy_phase_at site pre length (by omega)
    apply copyPhasePrefix key v dep ep call machine valid fp src site reg atSite (entered.trans run)
      ip counter loop pre.outerBoundary
    · intro j hj
      have addr : rsi.read start = rsi.read copy + BitVec.ofNat 64 (site.consumed copy size) := inv.rsi
      rw [addr,BitVec.add_assoc,← BitVec.ofNat_add]
      exact source _ (by omega)
    · intro j hj
      have addr : rdi.read start = rdi.read copy + BitVec.ofNat 64 (site.consumed copy size) := inv.rdi
      rw [addr,BitVec.add_assoc,← BitVec.ofNat_add]
      exact dest _ ⟨_,by omega,rfl⟩
  have headEq : P256.Proofs.Program.memcpyHead copy size = Common.Memory.memcpyHead copy size := rfl
  have first := copyHeadPrefix key image v dep ep call machine valid fp src (tick := entry)
    ⟨called.paired,fun here => (called.position here).1⟩
  have head := phase .headBytes first
  have words : RegisterEffect.Sequence (keyBodyTable w key) 3 0x2000dd79 GuardOp.live 0x2000dd83 (fun _ => False) := by
    cases w <;> first | exact copyWordSetup | contradiction
  have wordsAt := words.run key v dep ep call machine valid fp src head
  have bulk := phase .words (by simpa only [atPC,progress,copyPhaseTick,count,CryptoBridge.P256Body.CopySite.iterations,
      headEq,Nat.add_assoc,copyPC] using wordsAt)
  have tail : RegisterEffect.Sequence (keyBodyTable w key) 2 0x2000dd86 (fun _ => False) 0x2000dd8c GuardOp.live := by
    cases w <;> first | exact copyTailSetup | contradiction
  have tailAt := tail.run key v dep ep call machine valid fp src bulk
  have finished := phase .tailBytes (by simpa only [atPC,progress,copyPhaseTick,count,CryptoBridge.P256Body.CopySite.iterations,
      headEq,Nat.add_assoc,copyPC] using tailAt)
  let endTick := Common.Memory.memcpySteps copy size - 1
  have card : endTick+1 = Common.Memory.memcpySteps copy size := by simp [endTick,Common.Memory.memcpySteps]
  have retPC : atPC (entry+endTick) 0x2000dd8e GuardOp.live := by
    have boundary : endTick = progress .tailBytes + max (count .tailBytes) 1 := by
      simp only [endTick,progress,copyPhaseTick,count,CryptoBridge.P256Body.CopySite.iterations,headEq,
        Common.Memory.memcpySteps,Nat.add_sub_cancel]
    simpa only [boundary,Nat.add_assoc,atPC,copyPC,CryptoBridge.P256Body.CopySite.length,BitVec.ofNat_eq_ofNat,BitVec.reduceAdd] using finished
  obtain ⟨z,beforeRet,_,stateZ⟩ := (Common.Memory.memcpy_with_ticks pre length (by omega)).2.2.2.2
  have pathZ := entered.trans beforeRet
  obtain ⟨returned,elapsed,result,_,_⟩ := (Common.Memory.memcpy_with_ticks pre length low).1
  have oldSP : stackPtr copy = stackPtr initial - BitVec.ofNat 64 (depth+8) := stack
  have outSP : stackPtr returned = stackPtr initial - BitVec.ofNat 64 depth := by
    have sp : stackPtr returned = stackPtr copy + 8 := result.rsp
    rw [sp,oldSP,BitVec.ofNat_add,← BitVec.sub_sub]
    exact BitVec.sub_add_cancel _ (8 : BitVec 64)
  have retAt : StackPush.Located (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch initial
      (runnerRAM v) e.after (entry+endTick) GuardOp.live 0x2000dd8e (depth+8) := by
    refine ⟨retPC.paired,?_⟩
    intro r p k here
    have ip := retPC.rip here
    cases Option.some.inj (here.rawAdvances.1.symm.trans pathZ)
    exact ⟨ip,stateZ.stackPtr_eq.trans oldSP⟩
  have retRow : ∃ row, (keyBodyTable w key).lookup 0x2000dd8e = some row ∧ row.bytes = [0xc3] := by
    cases w <;> first | exact ⟨_,rfl,rfl⟩ | contradiction
  have past := nestedReturn key v dep ep call machine valid fp src retAt stackFit retRow (by
    intro r p k here
    cases Option.some.inj (here.rawAdvances.1.symm.trans pathZ)
    rw [stateZ.stackTop_eq pre (Nat.le_refl _)]
    exact Common.Memory.Copy.inProgram_low pre.returnInProgram) (by
      rw [Nat.add_assoc,card]; exact entered.trans elapsed) result.rip outSP
  simpa only [Nat.add_assoc,card] using past

end ProvableZdr.Gate.Proof.Crypto.HkdfRows
