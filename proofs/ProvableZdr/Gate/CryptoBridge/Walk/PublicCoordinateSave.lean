import ProvableZdr.Gate.CryptoBridge.Walk.PublicCoordinateProducts
import ProvableZdr.Gate.CryptoBridge.Walk.CopyRepeat
import ProvableZdr.Gate.CryptoBridge.Walk.NestedSlots
import P256.Proofs.PublicPoint.Normalize.Finish.Prepare

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.Program P256.Proofs.Program.ScalarFrame P256.Proofs.Field P256.Proofs.PublicPoint
attribute [local instance] bodyBindings

private theorem saveCoordinateSlots : NestedSlots table 1944 3352 9 0x10ea45 0x10ea81 := by
  apply NestedSlots.cons (NestedSlot.load (⟨0x10ea45,5,.sib 4 none 0 (.d8 32),64,0⟩ : ScalarLoad)
    (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) 1912 (by decide) (by decide)
    (fun _ _ sp => scalar_stack_address (frameOffset := 1944) (offset := 32) sp (by decide) (by decide)))
    (by exact ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩)
  apply NestedSlots.cons (NestedSlot.load (⟨0x10ea4a,5,.sib 4 none 0 (.d8 40),64,1⟩ : ScalarLoad)
    (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) 1904 (by decide) (by decide)
    (fun _ _ sp => scalar_stack_address (frameOffset := 1944) (offset := 40) sp (by decide) (by decide)))
    (by exact ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩)
  apply NestedSlots.cons (NestedSlot.store (⟨0x10ea4f,8,.sib 4 none 0 (.d32 1064),64,.move (.reg 0)⟩ : ScalarStore)
    (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) rfl 880 (by decide) (by decide) (by decide)
    (fun _ _ sp => scalar_stack_address (frameOffset := 1944) (offset := 1064) sp (by decide) (by decide)))
    (by exact ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩)
  apply NestedSlots.cons (NestedSlot.store (⟨0x10ea57,8,.sib 4 none 0 (.d32 1072),64,.move (.reg 1)⟩ : ScalarStore)
    (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) rfl 872 (by decide) (by decide) (by decide)
    (fun _ _ sp => scalar_stack_address (frameOffset := 1944) (offset := 1072) sp (by decide) (by decide)))
    (by exact ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩)
  apply NestedSlots.cons (NestedSlot.load (⟨0x10ea5f,5,.sib 4 none 0 (.d8 48),64,0⟩ : ScalarLoad)
    (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) 1896 (by decide) (by decide)
    (fun _ _ sp => scalar_stack_address (frameOffset := 1944) (offset := 48) sp (by decide) (by decide)))
    (by exact ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩)
  apply NestedSlots.cons (NestedSlot.store (⟨0x10ea64,8,.sib 4 none 0 (.d32 1080),64,.move (.reg 0)⟩ : ScalarStore)
    (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) rfl 864 (by decide) (by decide) (by decide)
    (fun _ _ sp => scalar_stack_address (frameOffset := 1944) (offset := 1080) sp (by decide) (by decide)))
    (by exact ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩)
  apply NestedSlots.cons (NestedSlot.load (⟨0x10ea6c,5,.sib 4 none 0 (.d8 56),64,0⟩ : ScalarLoad)
    (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) 1888 (by decide) (by decide)
    (fun _ _ sp => scalar_stack_address (frameOffset := 1944) (offset := 56) sp (by decide) (by decide)))
    (by exact ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩)
  apply NestedSlots.cons (NestedSlot.store (⟨0x10ea71,8,.sib 4 none 0 (.d32 1088),64,.move (.reg 0)⟩ : ScalarStore)
    (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) rfl 856 (by decide) (by decide) (by decide)
    (fun _ _ sp => scalar_stack_address (frameOffset := 1944) (offset := 1088) sp (by decide) (by decide)))
    (by exact ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩)
  apply NestedSlots.cons (NestedSlot.store (⟨0x10ea79,8,.sib 4 none 0 (.d32 1096),8,.move (.imm 0)⟩ : ScalarStore)
    (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) rfl 848 (by decide) (by decide) (by decide)
    (fun _ _ sp => scalar_stack_address (frameOffset := 1944) (offset := 1096) sp (by decide) (by decide)))
    (by exact ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩)
  exact .done

private theorem saveChoiceSlot : NestedSlots table 1944 3352 1 0x10ea97 0x10ea9f := by
  apply NestedSlots.cons (NestedSlot.store (⟨0x10ea97,8,.sib 4 none 0 (.d32 336),8,.move (.reg 5)⟩ : ScalarStore)
    (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) rfl 1608 (by decide) (by decide) (by decide)
    (fun _ _ sp => scalar_stack_address (frameOffset := 1944) (offset := 336) sp (by decide) (by decide)))
    (by exact ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩)
  exact .done

private theorem saveCopyArgs : RegisterEffect.Sequence table 4 0x10ea81 (fun _ => False) 0x10ea94 (fun _ => False) := by
  repeat' first
    | exact RegisterEffect.Sequence.stop
    | apply RegisterEffect.Sequence.cons (action := .keep) (after := fun _ => False)
        (by check_register_row) (fun _ h => h)

private theorem identityCopyArgs : RegisterEffect.Sequence table 4 0x10ea9f (fun _ => False) 0x10eab6 (fun _ => False) := by
  repeat' first
    | exact RegisterEffect.Sequence.stop
    | apply RegisterEffect.Sequence.cons (action := .keep) (after := fun _ => False)
        (by check_register_row) (fun _ h => h)

private theorem coordinateCopy {w : Wrapper} (image : (operation w).2.image = .p256) {args : (operation w).1}
    {h e ret state initial f g n m tick s t off dest live}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (path : Advances (returnBoundary initial) tick initial t)
    (pre : CalleePre s (returnBoundary initial) 0x10e6f0 32 65 3352)
    (inside : ∀ a, (Stack.region s 3352).Contains a → p256Owned w e a)
    (row : CopyRepeat.CopyRepeatRow table .words (P256.Spec.Program.Extracted.textAddress + BitVec.ofNat 64 off)) (codeBound : off + 3 < 118431)
    (ip : t.RIP = P256.Spec.Program.Extracted.textAddress + BitVec.ofNat 64 off)
    (atPC : P256At image v tick (P256.Spec.Program.Extracted.textAddress + BitVec.ofNat 64 off) live)
    (loop : P256.Proofs.Common.Instructions.RepMovsqAny.ReadyRepLoop 0x48 t 9)
    (fromBytes : t.regValue .rsi = 0x2024f0 ∨ t.regValue .rsi = stackPtr s - 912) (dst : t.regValue .rdi = stackPtr s - BitVec.ofNat 64 dest)
    (below : dest ≤ 3352) (above : 72 ≤ dest + 8) :
    P256At image v (tick + 9) (P256.Spec.Program.Extracted.textAddress + BitVec.ofNat 64 off + (3 : BitVec 64)) live := by
  have loaded : P256.Spec.Program.Routines.ProgramLoaded initial := by
    have saved := keyLoadedAtEntry valid
    cases w <;> first | exact saved | contradiction
  have later : P256.Spec.Program.Extracted.textAddress + BitVec.ofNat 64 off + (3 : BitVec 64) =
      P256.Spec.Program.Extracted.textAddress + BitVec.ofNat 64 (off+3) := by
    rw [BitVec.ofNat_add, BitVec.add_assoc]
    rfl
  have nextProgram : P256.Spec.Program.Routines.InProgram
      (P256.Spec.Program.Extracted.textAddress + BitVec.ofNat 64 off + (3 : BitVec 64)) := by
    rw [later]
    exact inProgram_of_textOffset _ codeBound
  apply CopyRepeat.copyPhasePrefix (p256Key image) v rc ep call machine valid fp src .words
    (forWrapper image (fun b => CopyRepeat.CopyRepeatRow b .words _) row) atPC path ip
    loop.counter (fun _ => loop) (boundary_ne_program pre.outerBoundary (inProgram_of_textOffset off (by omega)))
    (boundary_ne_program pre.outerBoundary nextProgram)
  · intro j hj
    change j < 72 at hj
    change v.watch (t.regValue .rsi + BitVec.ofNat 64 j)
    rcases fromBytes with addr | addr
    ·
      rw [addr]
      obtain ⟨val, measured⟩ := Normalize.Finish.constant_inProgram hj
      have hidx : (BitVec.ofNat 64 j).toNat = j := Nat.mod_eq_of_lt (by omega)
      have small : ((0x2024f0 : BitVec 64) + BitVec.ofNat 64 j).toNat = 0x2024f0+j := by
        rw [BitVec.toNat_add_of_lt (by rw [hidx]; change 0x2024f0 + j < 2^64; omega), hidx]
        rfl
      apply fp.ram _ (by rw [small]; omega) (Or.inr (by rw [small]; omega))
      rw [loaded _ _ measured]
      rfl
    ·
      rw [addr]
      have low : (stackPtr s - 912).toNat + 72 ≤ 2^32 :=
        (stack_sub_readable pre.stack (offset := 912) (len := 72) (by decide) (by decide)).low
      have hidx : (BitVec.ofNat 64 j).toNat = j := Nat.mod_eq_of_lt (by omega)
      apply ScalarStore.watchFootprint fp src (keyResidentAtEntry w v rc ep call fp)
      · rw [BitVec.toNat_add_of_lt (by rw [hidx]; omega), hidx]
        omega
      · exact inside _ (stack_contains pre (offset := 912) (len := 72) (by decide) (by decide) ⟨j,hj,rfl⟩)
  · intro j hj
    change p256Owned w e (t.regValue .rdi + BitVec.ofNat 64 j).toNat
    rw [dst]
    exact inside _ (stack_contains pre below above ⟨j,hj,rfl⟩)


theorem publicSaveCoordinates {w : Wrapper} (image : (operation w).2.image = .p256)
    {args : (operation w).1} {h e ret state initial f g n m start tick s t point}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (outer : Advances (returnBoundary initial) start initial s) (past : start ≤ tick)
    (path : Advances (returnBoundary initial) tick initial t)
    (base : P256At image v tick 0x10ea45 (fun _ => False))
    (pre : CalleePre s (returnBoundary initial) 0x10e6f0 32 65 3352)
    (coordinate : Normalize.Coordinates s t (returnBoundary initial) point)
    (inside : ∀ a, (Stack.region s 3352).Contains a → p256Owned w e a) :
    ∃ u, Advances (returnBoundary initial) 22 t u ∧ Normalize.Finish.Saved s u (returnBoundary initial) point ∧
      P256At image v (tick+22) 0x10ea97 (fun _ => False) := by
  let key := p256Key image
  obtain ⟨a,b,u,moved,_,setup,ip,loop,source,dest,rep,result⟩ := Normalize.Finish.save_coordinates_rows pre coordinate
  obtain ⟨movedRows,_⟩ := NestedSlots.run key v rc ep call machine valid fp src outer past pre.stack
    (pre.avoids _ (by simp)) inside
    (forWrapper image (fun b => NestedSlots b 1944 3352 9 0x10ea45 0x10ea81) saveCoordinateSlots) base
    (fun here => by
      have eq := RunResult.outOfFuel.inj (Option.some.inj (here.rawAdvances.1.symm.trans path))
      rw [eq]
      exact coordinate.rsp)
  have argsReady := RegisterEffect.Sequence.run key v rc ep call machine valid fp src
    (forWrapper image (fun b => RegisterEffect.Sequence b 4 0x10ea81 (fun _ => False) 0x10ea94
      (fun _ => False)) saveCopyArgs) movedRows
  have final := coordinateCopy (off := 0xea94) (dest := 1680) image v rc ep call machine valid fp src
    ((path.trans moved).trans setup) pre inside ⟨_,rfl,rfl,rfl,rfl⟩ (by decide) ip
    (by simp only [Nat.add_assoc] at argsReady; exact argsReady) loop
    (Or.inr (source.trans (by simp only [Normalize.Finish.frameBase,BitVec.sub_eq_add_neg,BitVec.add_assoc]; rfl)))
    (dest.trans (by simp only [Normalize.Finish.frameBase,BitVec.sub_eq_add_neg,BitVec.add_assoc]; rfl)) (by decide) (by decide)
  simp only [Nat.add_assoc] at final
  exact ⟨u,(moved.trans setup).trans rep,result,final⟩

theorem publicPrepareCoordinates {w : Wrapper} (image : (operation w).2.image = .p256)
    {args : (operation w).1} {h e ret state initial f g n m start tick s t point}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (outer : Advances (returnBoundary initial) start initial s) (past : start ≤ tick)
    (path : Advances (returnBoundary initial) tick initial t)
    (base : P256At image v tick 0x10ea97 (fun _ => False))
    (pre : CalleePre s (returnBoundary initial) 0x10e6f0 32 65 3352)
    (coordinate : Normalize.Finish.Saved s t (returnBoundary initial) point)
    (inside : ∀ a, (Stack.region s 3352).Contains a → p256Owned w e a) :
    ∃ u, Advances (returnBoundary initial) 14 t u ∧ Normalize.Finish.Prepared s u (returnBoundary initial) point ∧
      P256At image v (tick+14) 0x10eab9 (fun _ => False) := by
  let key := p256Key image
  obtain ⟨b,u,setup,ip,loop,source,dest,rep,result⟩ := Normalize.Finish.prepare_rows pre coordinate
  obtain ⟨movedRows,_⟩ := NestedSlots.run key v rc ep call machine valid fp src outer past pre.stack
    (pre.avoids _ (by simp)) inside
    (forWrapper image (fun b => NestedSlots b 1944 3352 1 0x10ea97 0x10ea9f) saveChoiceSlot) base
    (fun here => by
      have eq := RunResult.outOfFuel.inj (Option.some.inj (here.rawAdvances.1.symm.trans path))
      rw [eq]
      exact coordinate.rsp)
  have argsReady := RegisterEffect.Sequence.run key v rc ep call machine valid fp src
    (forWrapper image (fun b => RegisterEffect.Sequence b 4 0x10ea9f (fun _ => False) 0x10eab6
      (fun _ => False)) identityCopyArgs) movedRows
  have final := coordinateCopy (off := 0xeab6) (dest := 912) image v rc ep call machine valid fp src
    (path.trans setup) pre inside ⟨_,rfl,rfl,rfl,rfl⟩ (by decide) ip
    (by simp only [Nat.add_assoc] at argsReady; exact argsReady) loop
    (Or.inl source)
    (dest.trans (by simp only [Normalize.Finish.frameBase,BitVec.sub_eq_add_neg,BitVec.add_assoc]; rfl)) (by decide) (by decide)
  simp only [Nat.add_assoc] at final
  exact ⟨u,setup.trans rep,result,final⟩

end ProvableZdr.Gate.CryptoBridge.P256Body
