import ProvableZdr.Mallocng.AllocSlot.CounterState
import ProvableZdr.Llama2c.Img.Evals178
import ProvableZdr.Llama2c.Img.Evals179

namespace ProvableZdr.Mallocng.AllocSlot

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs StepsLe word)

theorem CounterRegs.context {v w} (keep : CounterRegs v w) : word w 15 = word v 15 :=
  congrArg (fun xs => Value.get 64 (List.getD xs 6 v[15])) keep.2

private theorem bcnt45 : (Fn.alloc_slot.ir place_alloc_slot).blocks 45 = some (Fn.alloc_slot.b45 place_alloc_slot) := rfl
private theorem bcnt46 : (Fn.alloc_slot.ir place_alloc_slot).blocks 46 = some (Fn.alloc_slot.b46 place_alloc_slot) := rfl
private theorem bcnt50 : (Fn.alloc_slot.ir place_alloc_slot).blocks 50 = some (Fn.alloc_slot.b50 place_alloc_slot) := rfl
private theorem bcnt51 : (Fn.alloc_slot.ir place_alloc_slot).blocks 51 = some (Fn.alloc_slot.b51 place_alloc_slot) := rfl
private theorem bcnt52 : (Fn.alloc_slot.ir place_alloc_slot).blocks 52 = some (Fn.alloc_slot.b52 place_alloc_slot) := rfl
private theorem bcnt53 : (Fn.alloc_slot.ir place_alloc_slot).blocks 53 = some (Fn.alloc_slot.b53 place_alloc_slot) := rfl

private theorem indexedBounce (v : Regs) (m : KernelData) (s : List (Frame KernelData)) (sc : Nat)
    (small : sc < 48) (cls : word v 12 = BitVec.ofNat 64 sc)
    (read : Readable m (ctxAddr + BitVec.ofNat 64 0x390) 1) :
    ∃ w, ((blk 44 Fn.alloc_slot.b44 v m s).blockStep image = .next (blk 52 Fn.alloc_slot.b52 w m s) ∨
      ((blk 44 Fn.alloc_slot.b44 v m s).blockStep image = .next (blk 45 Fn.alloc_slot.b45 w m s) ∧
       sc-7 < 32 ∧ word w 0 = BitVec.ofNat 64 (sc-7))) ∧ CounterRegs v w := by
  have pc : place_alloc_slot.pc Fn.alloc_slot.code 188 + 7 + (place_alloc_slot.rel32 Fn.alloc_slot.code 4).signExtend 64 =
      ctxAddr + BitVec.ofNat 64 0x390 := by decide +kernel
  have out := Fn.alloc_slot.b44_eval image.code m place_alloc_slot v
  rw [pc, ite_eq_left read] at out
  split at out
  · rw [Thread.blockStep_enter func_alloc_slot, out]
    exact ⟨_, .inl (mapLocal bcnt52 _ _ _ _), rfl, rfl⟩
  · next region =>
    change ¬ (!((cmpSpec ((word v 12 - 7).setWidth 32) 31).CF || (cmpSpec ((word v 12 - 7).setWidth 32) 31).ZF)) = true at region
    rw [cls] at region
    have bounds := (show ∀ k, k < 48 →
      (let a := ((BitVec.ofNat 64 k - 7).setWidth 32)
       ¬ (!( (cmpSpec a 31).CF || (cmpSpec a 31).ZF)) = true →
          k-7 < 32 ∧ a.setWidth 64 = BitVec.ofNat 64 (k-7)) by decide +kernel) sc small region
    rw [Thread.blockStep_enter func_alloc_slot, out]
    refine ⟨_, .inr ⟨mapLocal bcnt45 _ _ _ _, bounds.1, (BitVec.setWidth_eq _).trans ?_⟩, rfl, rfl⟩
    change ((word v 12 - 7).setWidth 32).setWidth 64 = _
    rw [cls]
    exact bounds.2

private theorem readBounce {E H entry m} (v : Regs) (s : List (Frame KernelData)) (i : Nat)
    (state : CounterState E H entry m) (code : E.code = image.code) (bound : i < 32)
    (index : word v 0 = BitVec.ofNat 64 i) (ctx : word v 15 = ctxAddr) :
    ∃ w, ((blk 45 Fn.alloc_slot.b45 v m s).blockStep image = .next (blk 50 Fn.alloc_slot.b50 w m s) ∨
      (blk 45 Fn.alloc_slot.b45 v m s).blockStep image = .next (blk 46 Fn.alloc_slot.b46 w m s)) ∧
      word w 0 = BitVec.ofNat 64 i ∧ CounterRegs v w := by
  have sx : cbwSpec 64 ((word v 0).setWidth 32) = BitVec.ofNat 64 i := by
    rw [index]; exact (show ∀ j, j<32 → cbwSpec 64 ((BitVec.ofNat 64 j).setWidth 32) = BitVec.ofNat 64 j by decide) i bound
  have a : word v 15 + cbwSpec 64 ((word v 0).setWidth 32) + 848 = ctxAddr + BitVec.ofNat 64 (0x350+i) := by
    rw [ctx, sx, BitVec.add_assoc, Nat.add_comm 0x350 i, BitVec.ofNat_add]; rfl
  have b : word v 15 + cbwSpec 64 ((word v 0).setWidth 32) + 880 = ctxAddr + BitVec.ofNat 64 (0x370+i) := by
    rw [ctx, sx, BitVec.add_assoc, Nat.add_comm 0x370 i, BitVec.ofNat_add]; rfl
  have ra := (state.byte code (0x350+i) (by unfold ctxSize; omega)).1
  have rb := (state.byte code (0x370+i) (by unfold ctxSize; omega)).1
  unfold word at a b
  have out := Fn.alloc_slot.b45_eval image.code m place_alloc_slot v
  rw [a, b, ite_eq_left ra, ite_eq_left rb] at out
  split at out
  · rw [Thread.blockStep_enter func_alloc_slot, out]
    exact ⟨_, .inl (mapLocal bcnt50 _ _ _ _), (BitVec.setWidth_eq _).trans sx, rfl, rfl⟩
  · rw [Thread.blockStep_enter func_alloc_slot, out]
    exact ⟨_, .inr (mapLocal bcnt46 _ _ _ _), (BitVec.setWidth_eq _).trans sx, rfl, rfl⟩

private theorem bounceAge (v : Regs) (m : KernelData) (s : List (Frame KernelData)) :
    ∃ w, ((blk 50 Fn.alloc_slot.b50 v m s).blockStep image = .next (blk 46 Fn.alloc_slot.b46 w m s) ∨
      (blk 50 Fn.alloc_slot.b50 v m s).blockStep image = .next (blk 51 Fn.alloc_slot.b51 w m s)) ∧
      word w 0 = word v 0 ∧ CounterRegs v w := by
  have out := Fn.alloc_slot.b50_eval image.code m place_alloc_slot v
  split at out
  · rw [Thread.blockStep_enter func_alloc_slot, out]
    exact ⟨_, .inl (mapLocal bcnt46 _ _ _ _), rfl, rfl, rfl⟩
  · rw [Thread.blockStep_enter func_alloc_slot, out]
    exact ⟨_, .inr (mapLocal bcnt51 _ _ _ _), rfl, rfl, rfl⟩

private theorem bumpBounce {E H entry m} (v : Regs) (s : List (Frame KernelData)) (i : Nat)
    (state : CounterState E H entry m) (code : E.code = image.code) (bound : i < 32)
    (index : word v 0 = BitVec.ofNat 64 i) (ctx : word v 15 = ctxAddr) :
    ∃ w z, (blk 51 Fn.alloc_slot.b51 v m s).blockStep image = .next (blk 46 Fn.alloc_slot.b46 w z s) ∧
      CounterRegs v w ∧ CounterState E H entry z := by
  have a : word v 15 + word v 0 + 880 = ctxAddr + BitVec.ofNat 64 (0x370+i) := by
    rw [ctx, index, BitVec.add_assoc, Nat.add_comm 0x370 i, BitVec.ofNat_add]; rfl
  have wr := (state.byte code (0x370+i) (by unfold ctxSize; omega)).2
  unfold word at a
  have out := Fn.alloc_slot.b51_eval image.code m place_alloc_slot v
  dsimp only at out
  rw [a, ite_eq_left wr] at out
  rw [Thread.blockStep_enter func_alloc_slot, out]
  exact ⟨_, _, mapLocal bcnt46 _ _ _ _, ⟨rfl, rfl⟩, state.put (k:=0x370+i) (by omega) (by omega) _⟩

private theorem calculatedBounce (v : Regs) (m : KernelData) (s : List (Frame KernelData)) :
    ∃ w, (blk 46 Fn.alloc_slot.b46 v m s).blockStep image = .next (blk 53 Fn.alloc_slot.b53 w m s) ∧ CounterRegs v w := by
  rw [Thread.blockStep_enter func_alloc_slot, Fn.alloc_slot.b46_eval]
  exact ⟨_, mapLocal bcnt53 _ _ _ _, rfl, rfl⟩

private theorem noBounce (v : Regs) (m : KernelData) (s : List (Frame KernelData)) :
    ∃ w, (blk 52 Fn.alloc_slot.b52 v m s).blockStep image = .next (blk 53 Fn.alloc_slot.b53 w m s) ∧ CounterRegs v w := by
  rw [Thread.blockStep_enter func_alloc_slot, Fn.alloc_slot.b52_eval]
  exact ⟨_, mapLocal bcnt53 _ _ _ _, rfl, rfl⟩

/-- Test the class before indexing the two 32-byte history arrays. The age
test can update exactly one bounce counter before the sequence test. -/
theorem group_bounce_path {E H entry m} (v : Regs) (s : List (Frame KernelData)) (sc : Nat)
    (state : CounterState E H entry m) (code : E.code = image.code) (small : sc < 48)
    (cls : word v 12 = BitVec.ofNat 64 sc) (ctx : word v 15 = ctxAddr) :
    ∃ w z, StepsLe image 80 (blk 44 Fn.alloc_slot.b44 v m s) (blk 53 Fn.alloc_slot.b53 w z s) ∧
      CounterRegs v w ∧ CounterState E H entry z := by
  obtain ⟨a, first, k1⟩ := indexedBounce v m s sc small cls (state.byte code 0x390 (by decide)).1
  rcases first with skip | ⟨start, bound, index⟩
  · obtain ⟨w, step, kw⟩ := noBounce a m s
    exact ⟨w, m, ((StepsLe.blockAt (n:=16) func_alloc_slot skip (by decide)).trans
      (StepsLe.blockAt (n:=16) func_alloc_slot step (by decide))).mono (by decide), k1.trans kw, state⟩
  · obtain ⟨b, look, bi, k2⟩ := readBounce a s (sc-7) state code bound index (k1.context.trans ctx)
    have go := StepsLe.blockAt (n:=16) func_alloc_slot start (by decide)
    rcases look with use | skip
    · obtain ⟨c, test, ci, k3⟩ := bounceAge b m s
      have from44 := go.trans (StepsLe.blockAt (n:=16) func_alloc_slot use (by decide))
      rcases test with old | young
      · obtain ⟨w, done, kw⟩ := calculatedBounce c m s
        exact ⟨w, m, ((from44.trans (StepsLe.blockAt (n:=16) func_alloc_slot old (by decide))).trans
          (StepsLe.blockAt (n:=16) func_alloc_slot done (by decide))).mono (by decide),
          k1.trans (k2.trans (k3.trans kw)), state⟩
      · obtain ⟨u,z,bump,ku,mem⟩ := bumpBounce c s (sc-7) state code bound (ci.trans bi) ((k1.trans (k2.trans k3)).context.trans ctx)
        obtain ⟨w, done, kw⟩ := calculatedBounce u z s
        exact ⟨w, z, ((from44.trans (StepsLe.blockAt (n:=16) func_alloc_slot young (by decide))).trans
          (StepsLe.blockAt (n:=16) func_alloc_slot bump (by decide))).trans (StepsLe.blockAt (n:=16) func_alloc_slot done (by decide)),
          k1.trans (k2.trans (k3.trans (ku.trans kw))), mem⟩
    · obtain ⟨w, done, kw⟩ := calculatedBounce b m s
      exact ⟨w, m, ((go.trans (StepsLe.blockAt (n:=16) func_alloc_slot skip (by decide))).trans
        (StepsLe.blockAt (n:=16) func_alloc_slot done (by decide))).mono (by decide), k1.trans (k2.trans kw), state⟩

end ProvableZdr.Mallocng.AllocSlot
