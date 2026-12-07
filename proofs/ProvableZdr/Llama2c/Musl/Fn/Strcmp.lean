import ProvableZdr.Llama2c.Img.Evals344
import ProvableZdr.Llama2c.Img.Evals345
import ProvableZdr.Llama2c.Musl.Fn.Direction

namespace ProvableZdr.Llama2c
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

namespace Strcmp

/-- The bytes musl actually inspects. At each offset both bytes are readable.
Equal nonzero pairs advance. A mismatch or a shared NUL determines the C int result. -/
inductive Scan (m : KernelData) (a b : BitVec 64) :
    BitVec 64 → Nat → BitVec 32 → Prop where
  | mismatch {i} (ra : Readable m (a + i) 1) (rb : Readable m (b + i) 1)
      (ne : memLoad m (a + i) 8 ≠ memLoad m (b + i) 8) :
      Scan m a b i 0 ((memLoad m (a + i) 8).setWidth 32 - (memLoad m (b + i) 8).setWidth 32)
  | nul {i} (ra : Readable m (a + i) 1) (rb : Readable m (b + i) 1)
      (az : memLoad m (a + i) 8 = 0) (bz : memLoad m (b + i) 8 = 0) : Scan m a b i 0 0
  | same {i n r} (ra : Readable m (a + i) 1) (rb : Readable m (b + i) 1)
      (eq : memLoad m (a + i) 8 = memLoad m (b + i) 8) (nz : memLoad m (b + i) 8 ≠ 0)
      (rest : Scan m a b (i + 1) n r) : Scan m a b i (n + 1) r

structure Context extends Call where
  prefixLen : Nat
  result : BitVec 32

def spec : FnSpec KernelData where
  Ctx := Context
  pre c v m := c.Holds v m ∧ c.Returnable ∧
    Scan m (word v 7) (word v 6) 0 c.prefixLen c.result
  post c o := c.Returns o ∧ o.store = c.mem ∧ word o.values 0 = c.result.setWidth 64

set_option maxRecDepth 8192 in
theorem lookup : image.func "strcmp" = some (Fn.strcmp.ir place_strcmp) :=
  Image.ofList_func (code := code) namesNodup (e := ⟨Fn.strcmp.fn, place_strcmp⟩)
    (i := entries.findIdx (fun e => e.fn.name == "strcmp")) rfl

private noncomputable abbrev block (b : Nat) (body : Placement → Body KernelData)
    (v : Regs) (m : KernelData) : Thread KernelData :=
  ⟨"strcmp", b, 0, ⟨v, body place_strcmp, m⟩, []⟩

private theorem start (v : Regs) (m : KernelData) :
    ∃ u, (block 0 Fn.strcmp.b0 v m).blockStep image = .next (block 1 Fn.strcmp.b1 u m) ∧
      KeepDF v u ∧ word u 7 = word v 7 ∧ word u 6 = word v 6 ∧ word u 0 = 0 := by
  refine ⟨?_, ?step, ?_⟩
  case step =>
    rw [Thread.blockStep_enter lookup, Fn.strcmp.b0_eval]
    simp only [Thread.transfer_jump_local, Thread.enter_of_func lookup, Fn.strcmp.ir,
      Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  exact ⟨⟨Keep.refl _, rfl⟩, rfl, rfl, rfl⟩

private theorem compareBytes (v : Regs) (m : KernelData)
    (x y : BitVec 8)
    (ra : Readable m (word v 7 + word v 0) 1) (rb : Readable m (word v 6 + word v 0) 1)
    (hx : memLoad m (word v 7 + word v 0) 8 = x) (hy : memLoad m (word v 6 + word v 0) 8 = y) :
    ∃ u, (block 1 Fn.strcmp.b1 v m).blockStep image =
        .next (if x = y then block 2 Fn.strcmp.b2 u m else block 4 Fn.strcmp.b4 u m) ∧
      KeepDF v u ∧ word u 7 = word v 7 ∧ word u 6 = word v 6 ∧ word u 0 = word v 0 ∧
      word u 1 = x.setWidth 64 ∧ word u 2 = y.setWidth 64 := by
  unfold word at ra rb hx hy
  rw [Thread.blockStep_enter lookup, Fn.strcmp.b1_eval]
  simp only [ra, rb, hx, hy, ↓reduceIte, cmpSpec_ZF, Bool.not_eq_true', beq_eq_false_iff_ne, ite_not]
  by_cases eq : x = y
  all_goals
    refine ⟨?_, ?step, ?_⟩
    case step =>
      first | rw [ite_eq_left eq, ite_eq_left eq] | rw [ite_eq_right eq, ite_eq_right eq]
      simp only [Thread.transfer_jump_local, Thread.enter_of_func lookup, Fn.strcmp.ir,
        Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
      rfl
    exact ⟨⟨Keep.refl _, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩

private theorem advance (v : Regs) (m : KernelData) (y : BitVec 8) (hy : word v 2 = y.setWidth 64) :
    ∃ u, (block 2 Fn.strcmp.b2 v m).blockStep image =
        .next (if y = 0 then block 3 Fn.strcmp.b3 u m else block 1 Fn.strcmp.b1 u m) ∧
      KeepDF v u ∧ word u 7 = word v 7 ∧ word u 6 = word v 6 ∧ word u 0 = word v 0 + 1 ∧
      word u 2 = word v 2 := by
  unfold word at hy
  rw [Thread.blockStep_enter lookup, Fn.strcmp.b2_eval]
  simp only [hy, BitVec.setWidth_setWidth_of_le _ (by decide : 8 ≤ 64), BitVec.setWidth_eq,
    BitVec.and_self, testFlags, Option.getD_some, Bool.not_eq_true', beq_eq_false_iff_ne, ite_not]
  by_cases eq : y = 0
  all_goals
    refine ⟨?_, ?step, ?_⟩
    case step =>
      first | rw [ite_eq_left eq, ite_eq_left eq] | rw [ite_eq_right eq, ite_eq_right eq]
      simp only [Thread.transfer_jump_local, Thread.enter_of_func lookup, Fn.strcmp.ir,
        Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
      rfl
    exact ⟨⟨Keep.refl _, rfl⟩, rfl, rfl, rfl, rfl⟩

private theorem finish (c : Call) (v : Regs) (hk : KeepDF c.args v) (ret : c.Returnable) :
    ∃ o, ExecWithin image 2 (block 5 Fn.strcmp.b5 v c.mem) o ∧
      c.Returns o ∧ o.store = c.mem ∧ o.values[22] = c.args[22] ∧
      word o.values 0 = (((word v 0).setWidth 32 - (word v 2).setWidth 32).setWidth 64) := by
  have read : Readable c.mem (v[4].get 64) 8 := by rw [hk.kept.2.1]; exact ret.1
  have low : (memLoad c.mem (v[4].get 64) 64).toNat < Memory.userLimit := by
    rw [hk.kept.2.1]; exact ret.2
  refine ⟨?_, ExecWithin.doneAt lookup ?step (by decide : (Fn.strcmp.counts 5).length ≤ 2), ?_⟩
  case step =>
    rw [Thread.blockStep_enter lookup, Fn.strcmp.b5_eval]
    simp only [read, low, and_self, ↓reduceIte, Thread.transfer_returned, Thread.ret_nil]
    rfl
  exact ⟨(leaf_returns hk.kept rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl).1, rfl, hk.df, rfl⟩


private theorem mismatchResult (v : Regs) (m : KernelData) :
    ∃ u, (block 4 Fn.strcmp.b4 v m).blockStep image = .next (block 5 Fn.strcmp.b5 u m) ∧
      KeepDF v u ∧ word u 0 = ((word v 1).setWidth 8).setWidth 64 ∧ word u 2 = word v 2 := by
  refine ⟨?_, ?step, ?_⟩
  case step =>
    rw [Thread.blockStep_enter lookup, Fn.strcmp.b4_eval]
    simp only [Thread.transfer_jump_local, Thread.enter_of_func lookup, Fn.strcmp.ir,
      Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  exact ⟨⟨Keep.refl _, rfl⟩, rfl, rfl⟩

private theorem zeroResult (v : Regs) (m : KernelData) :
    ∃ u, (block 3 Fn.strcmp.b3 v m).blockStep image = .next (block 5 Fn.strcmp.b5 u m) ∧
      KeepDF v u ∧ word u 0 = 0 ∧ word u 2 = word v 2 := by
  refine ⟨?_, ?step, ?_⟩
  case step =>
    rw [Thread.blockStep_enter lookup, Fn.strcmp.b3_eval]
    simp only [Thread.transfer_jump_local, Thread.enter_of_func lookup, Fn.strcmp.ir,
      Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  exact ⟨⟨Keep.refl _, rfl⟩, rfl, rfl⟩

private theorem run (c : Call) (ret : c.Returnable) {a b i n r}
    (scan : Scan c.mem a b i n r) (v : Regs)
    (keep : KeepDF c.args v) (ha : word v 7 = a) (hb : word v 6 = b) (hi : word v 0 = i) :
    ∃ o, ExecWithin image (7 * n + 11) (block 1 Fn.strcmp.b1 v c.mem) o ∧
      (c.Returns o ∧ o.store = c.mem ∧ word o.values 0 = r.setWidth 64) ∧ o.values[22] = c.args[22] := by
  induction scan generalizing v with
  | mismatch ra rb ne =>
    obtain ⟨u, s, k, _, _, _, hx, hy⟩ := compareBytes v c.mem _ _
      (by simpa only [ha, hi] using ra) (by simpa only [hb, hi] using rb)
      (by rw [ha, hi]) (by rw [hb, hi])
    rw [ite_eq_right ne] at s
    obtain ⟨v', s', k', h0, h2⟩ := mismatchResult u c.mem
    obtain ⟨o, h, post, mem, df, val⟩ := finish c v' ((keep.trans k).trans k') ret
    refine ⟨o, (ExecWithin.step lookup (N := 4) (by decide) (by decide) s
      (ExecWithin.step lookup (N := 1) (by decide) (by decide) s' h)).mono (by decide),
      ⟨post, mem, ?_⟩, df⟩
    rw [val, h0, h2, hx, hy]
    simp
  | nul ra rb az bz =>
    obtain ⟨u, s, k, _, _, _, _, hy⟩ := compareBytes v c.mem 0 0
      (by simpa only [ha, hi] using ra) (by simpa only [hb, hi] using rb)
      (by simpa only [ha, hi] using az) (by simpa only [hb, hi] using bz)
    rw [ite_eq_left rfl] at s
    obtain ⟨v', s', k', _, _, _, h2'⟩ := advance u c.mem 0 hy
    rw [ite_eq_left rfl] at s'
    obtain ⟨w, s'', k'', h0, h2⟩ := zeroResult v' c.mem
    obtain ⟨o, h, post, mem, df, val⟩ := finish c w (((keep.trans k).trans k').trans k'') ret
    exact ⟨o, ExecWithin.step lookup (N := 4) (by decide) (by decide) s
      (ExecWithin.step lookup (N := 3) (by decide) (by decide) s'
        (ExecWithin.step lookup (N := 2) (by decide) (by decide) s'' h)),
      ⟨post, mem, by rw [val, h0, h2, h2', hy]; rfl⟩, df⟩
  | same ra rb eq nz rest ih =>
    obtain ⟨u, s, k, ua, ub, ui, _, hy⟩ := compareBytes v c.mem _ _
      (by simpa only [ha, hi] using ra) (by simpa only [hb, hi] using rb)
      (by rw [ha, hi]) (by rw [hb, hi])
    rw [ite_eq_left eq] at s
    obtain ⟨v', s', k', va, vb, vi, _⟩ := advance u c.mem _ hy
    rw [ite_eq_right nz] at s'
    obtain ⟨o, h, post⟩ := ih v' ((keep.trans k).trans k') (va.trans (ua.trans ha))
      (vb.trans (ub.trans hb)) (by rw [vi, ui, hi])
    exact ⟨o, (ExecWithin.step lookup (N := 4) (by decide) (by decide) s
      (ExecWithin.step lookup (N := 3) (by decide) (by decide) s' h)).mono (by omega), post⟩

/-- Counted binary contract, including the two unsigned-byte loads and all return paths. -/
theorem within_df : SatisfiesWithin image "strcmp" (withDirection spec (·.args)) (fun c => 7 * c.prefixLen + 15) := by
  rintro c _ _ ⟨⟨rfl, rfl⟩, ret, scan⟩
  obtain ⟨u, s, k, ha, hb, hi⟩ := start c.args c.mem
  obtain ⟨o, h, post⟩ := run c.toCall ret scan u k ha hb hi
  have ent : Thread.enterFn image "strcmp" c.args c.mem [] =
      some (block 0 Fn.strcmp.b0 c.args c.mem) := by rw [Thread.enterFn_of_func lookup]; rfl
  exact ⟨_, o, ent, (ExecWithin.step lookup (N := 4) (by decide) (by decide) s h).mono
    (by change 4 + (7 * c.prefixLen + 11) ≤ 7 * c.prefixLen + 15; omega), post⟩

theorem within : SatisfiesWithin image "strcmp" spec (fun c => 7 * c.prefixLen + 15) :=
  withoutDirection within_df

end Strcmp
end ProvableZdr.Llama2c
