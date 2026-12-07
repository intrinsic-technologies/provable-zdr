import ProvableZdr.Llama2c.Img.Evals470
import ProvableZdr.Llama2c.Img.Evals471
import ProvableZdr.Llama2c.Musl.Fn.SortDispatch
import X86Proofs.Refine.Lemma.Norm

namespace ProvableZdr.Llama2c.Sift

open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

theorem lookup : image.func "sift" = some (Fn.sift.ir place_sift) :=
  Image.ofList_func (code := code) namesNodup (e := ⟨Fn.sift.fn, place_sift⟩)
    (i := entries.findIdx (fun e => e.fn.name == "sift")) rfl

noncomputable abbrev block (b : Nat) (body : Placement → Body KernelData) (v : Regs)
    (m : KernelData) (s : List (Frame KernelData)) : Thread KernelData :=
  ⟨"sift", b, 0, ⟨v, body place_sift, m⟩, s⟩

local macro "local_step" : tactic => `(tactic|
  simp only [Thread.transfer_jump_local, Thread.enter_of_func lookup, Fn.sift.ir, Table.reduceGet?,
    Option.map_some, Thread.Outcome.ofOption_some])

/-- Values needed again after the child choice and the subsequent pointer store. -/
structure Saved (v w : Regs) : Prop where
  sp : w[4] = v[4]
  comparator : w[13] = v[13]
  stride : w[15] = v[15]
  df : w[22] = v[22]
  controls : savedControls w = savedControls v

def arSlot (v : Regs) : BitVec 64 := word v 4 + 24
def nextSlot (v : Regs) (m : KernelData) := memLoad m (arSlot v) 64 + (word v 5 <<< 3)

private theorem appendChild (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (ptr : Readable m (arSlot v) 8) (write : Writable code m (nextSlot v m) 8) :
    ∃ w, (block 5 Fn.sift.b5 v m s).blockStep image =
      .next (block 6 Fn.sift.b6 w (memStore m (nextSlot v m) (word v 14)) s) ∧
      Saved v w ∧ w[3] = v[3] ∧ w[14] = v[14] ∧ word w 5 = word v 5 + 1 := by
  rw [Thread.blockStep_enter lookup, Fn.sift.b5_eval]
  simp only [nextSlot, arSlot, word] at ptr write ⊢
  try dsimp only
  simp only [image_code, ptr, write, ↓reduceIte]
  local_step
  exact ⟨_, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

/-- The machine records the left child on a nonnegative comparison, decreasing the
Leonardo order by one. A negative comparison records the right child and decreases it by two. -/
theorem descend (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (ptr : Readable m (arSlot v) 8) (write : Writable code m (nextSlot v m) 8) :
    let right := ((word v 0).setWidth 32).msb
    let child := if right then word v 12 else word v 14
    let delta : BitVec 32 := if right then 2 else 1
    ∃ w, StepsLe image 8 (block 3 Fn.sift.b3 v m s)
      (block 6 Fn.sift.b6 w (memStore m (nextSlot v m) child) s) ∧
      Saved v w ∧ (word w 3).setWidth 32 = (word v 3).setWidth 32 - delta ∧
      word w 14 = child ∧ word w 5 = word v 5 + 1 := by
  dsimp only
  have choose (r : Bool) (test : ((word v 0).setWidth 32).msb = r) :
      ∃ u, (block 3 Fn.sift.b3 v m s).blockStep image =
        .next (if r then block 13 Fn.sift.b13 u m s else block 4 Fn.sift.b4 u m s) ∧
        Saved v u ∧ u[3] = v[3] ∧ u[5] = v[5] ∧ u[12] = v[12] ∧ u[14] = v[14] := by
    rw [Thread.blockStep_enter lookup, Fn.sift.b3_eval]
    unfold word at test
    try dsimp only
    cases r <;> simp only [Refine.testFlags_SF, BitVec.and_self, test, ↓reduceIte, Bool.false_eq_true] <;> local_step
    all_goals exact ⟨_, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
  let r := ((word v 0).setWidth 32).msb
  obtain ⟨u, first, saveU, rank, path, rt, lf⟩ := choose r rfl
  have select (right : Bool) : ∃ w,
      (if right then block 13 Fn.sift.b13 u m s else block 4 Fn.sift.b4 u m s).blockStep image =
        .next (block 5 Fn.sift.b5 w m s) ∧ Saved u w ∧ w[5] = u[5] ∧
        (word w 3).setWidth 32 = (word v 3).setWidth 32 - (if right then 2 else 1) ∧
        word w 14 = (if right then word v 12 else word v 14) := by
    cases right <;> simp only [Bool.false_eq_true, ↓reduceIte]
    all_goals
      first | rw [Thread.blockStep_enter lookup, Fn.sift.b4_eval] | rw [Thread.blockStep_enter lookup, Fn.sift.b13_eval]
      try dsimp only
      local_step
      refine ⟨_, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, ?_, ?_⟩
      · unfold word
        rw [← rank]
        first
        | change ((BitVec.setWidth 64 ((word u 3).setWidth 32 - 1)).setWidth 32) = _
        | change ((BitVec.setWidth 64 ((word u 3).setWidth 32 - 2)).setWidth 32) = _
        simp only [word, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
      · first | exact congrArg (Value.get 64) lf | change word u 12 = word v 12; exact congrArg (Value.get 64) rt
  obtain ⟨w, second, saveW, idx, decrease, child⟩ := select r
  have ar : arSlot w = arSlot v := congrArg (fun x : Value => x.get 64 + 24) (saveW.sp.trans saveU.sp)
  have slot : nextSlot w m = nextSlot v m := by simp only [nextSlot, ar, word, idx, path]
  obtain ⟨z, third, saveZ, finalRank, finalHead, index⟩ :=
    appendChild w m s (ar ▸ ptr) (slot ▸ write)
  rw [slot, child] at third
  refine ⟨z, ?_, ⟨saveZ.sp.trans (saveW.sp.trans saveU.sp),
      saveZ.comparator.trans (saveW.comparator.trans saveU.comparator),
      saveZ.stride.trans (saveW.stride.trans saveU.stride), saveZ.df.trans (saveW.df.trans saveU.df),
      saveZ.controls.trans (saveW.controls.trans saveU.controls)⟩, ?_, ?_, ?_⟩
  · have one := StepsLe.blockAt lookup first (by decide : max 1 (Fn.sift.counts 3).length ≤ 2)
    have three := StepsLe.blockAt lookup third (by decide : max 1 (Fn.sift.counts 5).length ≤ 3)
    have two : StepsLe image 3 (if r then block 13 Fn.sift.b13 u m s else block 4 Fn.sift.b4 u m s)
        (block 5 Fn.sift.b5 w m s) := by
      cases hr : r <;> simp only [hr, Bool.false_eq_true, ↓reduceIte] at second ⊢
      · exact StepsLe.blockAt lookup second (by decide : max 1 (Fn.sift.counts 4).length ≤ 3)
      · exact StepsLe.blockAt lookup second (by decide : max 1 (Fn.sift.counts 13).length ≤ 3)
    exact (one.trans two).trans three
  · simpa only [r, word, finalRank] using decrease
  · simpa only [r, word, finalHead] using child
  · simpa only [word, idx, path] using index

end ProvableZdr.Llama2c.Sift
