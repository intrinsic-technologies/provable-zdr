import ProvableZdr.Llama2c.Img.Evals336
import ProvableZdr.Llama2c.Img.Evals337
import ProvableZdr.Llama2c.Basic.Common

namespace ProvableZdr.Llama2c
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

namespace Atoi

def ascii (d : Fin 10) : BitVec 8 := BitVec.ofNat 8 (48 + d.val)

inductive Digits (k : KernelData) : BitVec 64 → List (Fin 10) → Prop where
  | endAt {p} (read : Readable k p 1) (nul : memLoad k p 8 = 0) : Digits k p []
  | digitAt {p d ds} (read : Readable k p 1) (digit : memLoad k p 8 = ascii d)
      (tail : Digits k (p + 1) ds) : Digits k p (d :: ds)

def accum (a : BitVec 32) (d : Fin 10) : BitVec 32 := 10 * a - BitVec.ofNat 32 d.val

structure Context extends Call where
  firstDigit : Fin 10
  rest : List (Fin 10)

def spec : FnSpec KernelData where
  Ctx := Context
  pre c v m := c.Holds v m ∧ c.Returnable ∧ Digits m (word v 7) (c.firstDigit :: c.rest)
  post c o := c.Returns o ∧ o.store = c.mem ∧
    word o.values 0 = (- (c.firstDigit :: c.rest).foldl accum 0).setWidth 64

set_option maxRecDepth 8192 in
private theorem lookup_atoi : image.func "atoi" = some (Fn.atoi.ir place_atoi) :=
  Image.ofList_func (code := code) namesNodup (e := ⟨Fn.atoi.fn, place_atoi⟩)
    (i := entries.findIdx (fun e => e.fn.name == "atoi")) rfl

private noncomputable abbrev block (b : Nat) (body : Placement → Body KernelData)
    (v : Regs) (m : KernelData) : Thread KernelData := ⟨"atoi", b, 0, ⟨v, body place_atoi, m⟩, []⟩

private theorem initialTest : ∀ d : Fin 10, ¬ ((cmpSpec ((ascii d).signExtend 32 - 9) 4).CF ||
    (cmpSpec ((ascii d).signExtend 32 - 9) 4).ZF) = true := by decide +kernel
private theorem lowByte : ∀ d : Fin 10, (((ascii d).signExtend 32).setWidth 64).setWidth 8 = ascii d := by decide +kernel
private theorem signTest3 : ∀ d : Fin 10, ¬ (cmpSpec (ascii d) 32).ZF = true := by decide +kernel
private theorem signTest4 : ∀ d : Fin 10, ¬ (cmpSpec (ascii d) 43).ZF = true := by decide +kernel
private theorem signTest5 : ∀ d : Fin 10, (!(cmpSpec (ascii d) 45).ZF) = true := by decide +kernel
private theorem isDigit : ∀ d : Fin 10, ((cmpSpec ((ascii d).signExtend 32 - 48) 9).CF ||
    (cmpSpec ((ascii d).signExtend 32 - 48) 9).ZF) = true := by decide +kernel
private theorem valueDigit : ∀ d : Fin 10,
    ((((ascii d).signExtend 32 - 48).setWidth 64).setWidth 32) = BitVec.ofNat 32 d.val := by decide +kernel

private theorem stage0 (v : Regs) (m : KernelData)  :
    ∃ u, (block 0 Fn.atoi.b0 v m).blockStep image = .next (block 2 Fn.atoi.b2 u m) ∧
      Keep v u ∧ word u 7 = word v 7 := by
  refine ⟨?_, ?step, ?_⟩
  case step =>
      rw [Thread.blockStep_enter lookup_atoi, Fn.atoi.b0_eval]
      simp only [Thread.transfer_jump_local, Thread.enter_of_func lookup_atoi, Fn.atoi.ir,
        Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
      rfl
  exact ⟨Keep.refl _, rfl⟩

private theorem stage2 (v : Regs) (m : KernelData) (read : Readable m (word v 7) 1)
    (d : Fin 10)
    (val : memLoad m (word v 7) 8 = ascii d) :
    ∃ u, (block 2 Fn.atoi.b2 v m).blockStep image = .next (block 3 Fn.atoi.b3 u m) ∧
      Keep v u ∧ word u 7 = word v 7 ∧ (word u 2).setWidth 8 = ascii d := by
  refine ⟨?_, ?step, ?_⟩
  case step =>
      rw [Thread.blockStep_enter lookup_atoi, Fn.atoi.b2_eval]
      unfold word at read val
      simp only [read, val, ↓reduceIte]
      rw [ite_eq_right (initialTest d)]
      simp only [Thread.transfer_jump_local, Thread.enter_of_func lookup_atoi, Fn.atoi.ir,
        Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
      rfl
  exact ⟨Keep.refl _, rfl, by exact lowByte d⟩

private theorem stage3 (v : Regs) (m : KernelData) (d : Fin 10)
    (val : (word v 2).setWidth 8 = ascii d) :
    ∃ u, (block 3 Fn.atoi.b3 v m).blockStep image = .next (block 4 Fn.atoi.b4 u m) ∧
      Keep v u ∧ word u 7 = word v 7 ∧ (word u 2).setWidth 8 = ascii d := by
  refine ⟨?_, ?step, ?_⟩
  case step =>
      rw [Thread.blockStep_enter lookup_atoi, Fn.atoi.b3_eval]
      unfold word at val
      rw [val]
      rw [ite_eq_right (signTest3 d)]
      simp only [Thread.transfer_jump_local, Thread.enter_of_func lookup_atoi, Fn.atoi.ir,
        Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
      rfl
  exact ⟨Keep.refl _, rfl, val⟩

private theorem stage4 (v : Regs) (m : KernelData) (d : Fin 10)
    (val : (word v 2).setWidth 8 = ascii d) :
    ∃ u, (block 4 Fn.atoi.b4 v m).blockStep image = .next (block 5 Fn.atoi.b5 u m) ∧
      Keep v u ∧ word u 7 = word v 7 ∧ (word u 2).setWidth 8 = ascii d ∧ word u 1 = 0 := by
  refine ⟨?_, ?step, ?_⟩
  case step =>
      rw [Thread.blockStep_enter lookup_atoi, Fn.atoi.b4_eval]
      unfold word at val
      rw [val]
      rw [ite_eq_right (signTest4 d)]
      simp only [Thread.transfer_jump_local, Thread.enter_of_func lookup_atoi, Fn.atoi.ir,
        Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
      rfl
  exact ⟨Keep.refl _, rfl, val, rfl⟩

private theorem stage5 (v : Regs) (m : KernelData) (d : Fin 10)
    (val : (word v 2).setWidth 8 = ascii d) :
    ∃ u, (block 5 Fn.atoi.b5 v m).blockStep image = .next (block 8 Fn.atoi.b8 u m) ∧
      Keep v u ∧ word u 7 = word v 7 ∧ word u 1 = word v 1 := by
  refine ⟨?_, ?step, ?_⟩
  case step =>
      rw [Thread.blockStep_enter lookup_atoi, Fn.atoi.b5_eval]
      unfold word at val
      rw [val]
      rw [ite_eq_left (signTest5 d)]
      simp only [Thread.transfer_jump_local, Thread.enter_of_func lookup_atoi, Fn.atoi.ir,
        Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
      rfl
  exact ⟨Keep.refl _, rfl, rfl⟩

private theorem stage8 (v : Regs) (m : KernelData)  :
    ∃ u, (block 8 Fn.atoi.b8 v m).blockStep image = .next (block 10 Fn.atoi.b10 u m) ∧
      Keep v u ∧ word u 7 = word v 7 ∧ word u 1 = word v 1 ∧ (word u 0).setWidth 32 = 0 := by
  refine ⟨?_, ?step, ?_⟩
  case step =>
      rw [Thread.blockStep_enter lookup_atoi, Fn.atoi.b8_eval]
      simp only [Thread.transfer_jump_local, Thread.enter_of_func lookup_atoi, Fn.atoi.ir,
        Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
      rfl
  exact ⟨Keep.refl _, rfl, rfl, rfl⟩

private theorem stage9 (v : Regs) (m : KernelData)  :
    ∃ u, (block 9 Fn.atoi.b9 v m).blockStep image = .next (block 10 Fn.atoi.b10 u m) ∧
      Keep v u ∧ word u 7 = word v 7 + 1 ∧ word u 1 = word v 1 ∧ (word u 0).setWidth 32 = 10 * (word v 0).setWidth 32 - (word v 2).setWidth 32 := by
  refine ⟨?_, ?step, ?_⟩
  case step =>
      rw [Thread.blockStep_enter lookup_atoi, Fn.atoi.b9_eval]
      simp only [Thread.transfer_jump_local, Thread.enter_of_func lookup_atoi, Fn.atoi.ir,
        Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
      rfl
  refine ⟨Keep.refl _, rfl, rfl, ?_⟩
  change (((word v 0 + (word v 0 <<< 2)).setWidth 32 +
      (word v 0 + (word v 0 <<< 2)).setWidth 32 - (word v 2).setWidth 32).setWidth 64).setWidth 32 = _
  bv_omega

private theorem digit (v : Regs) (m : KernelData) (read : Readable m (word v 7) 1)
    (d : Fin 10)
    (val : memLoad m (word v 7) 8 = ascii d) :
    ∃ u, (block 10 Fn.atoi.b10 v m).blockStep image = .next (block 9 Fn.atoi.b9 u m) ∧
      Keep v u ∧ word u 7 = word v 7 ∧ word u 1 = word v 1 ∧ word u 0 = word v 0 ∧ (word u 2).setWidth 32 = BitVec.ofNat 32 d.val := by
  refine ⟨?_, ?step, ?_⟩
  case step =>
      rw [Thread.blockStep_enter lookup_atoi, Fn.atoi.b10_eval]
      unfold word at read val
      simp only [read, val, ↓reduceIte]
      rw [ite_eq_left (isDigit d)]
      simp only [Thread.transfer_jump_local, Thread.enter_of_func lookup_atoi, Fn.atoi.ir,
        Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
      rfl
  exact ⟨Keep.refl _, rfl, rfl, rfl, by exact valueDigit d⟩

private theorem terminator (v : Regs) (m : KernelData) (read : Readable m (word v 7) 1)
    (val : memLoad m (word v 7) 8 = 0) :
    ∃ u, (block 10 Fn.atoi.b10 v m).blockStep image = .next (block 11 Fn.atoi.b11 u m) ∧
      Keep v u ∧ word u 1 = word v 1 ∧ word u 0 = word v 0 := by
  refine ⟨?_, ?step, ?_⟩
  case step =>
      rw [Thread.blockStep_enter lookup_atoi, Fn.atoi.b10_eval]
      unfold word at read val
      simp only [read, val, ↓reduceIte]
      rw [ite_eq_right (by decide : ¬((cmpSpec ((0 : BitVec 8).signExtend 32 - 48) 9).CF ||
        (cmpSpec ((0 : BitVec 8).signExtend 32 - 48) 9).ZF) = true)]
      simp only [Thread.transfer_jump_local, Thread.enter_of_func lookup_atoi, Fn.atoi.ir,
        Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
      rfl
  exact ⟨Keep.refl _, rfl, rfl⟩

private theorem finish (c : Call) (ret : c.Returnable) (v : Regs) (keep : Keep c.args v)
    (sign : word v 1 = 0) :
    ∃ o, ExecWithin image 5 (block 11 Fn.atoi.b11 v c.mem) o ∧ c.Returns o ∧ o.store = c.mem ∧
      word o.values 0 = (-(word v 0).setWidth 32).setWidth 64 := by
  have read : Readable c.mem (v[4].get 64) 8 := by rw [keep.2.1]; exact ret.1
  have low : (memLoad c.mem (v[4].get 64) 64).toNat < Memory.userLimit := by rw [keep.2.1]; exact ret.2
  refine ⟨?_, ExecWithin.doneAt lookup_atoi ?done (by decide : (Fn.atoi.counts 11).length ≤ 5), ?_⟩
  case done =>
    rw [Thread.blockStep_enter lookup_atoi, Fn.atoi.b11_eval]
    unfold word at sign
    simp only [read, low, and_self, ↓reduceIte, sign, Thread.transfer_returned, Thread.ret_nil]
    rfl
  exact ⟨(leaf_returns keep rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl).1, rfl, rfl⟩

private theorem loop (c : Call) (ret : c.Returnable) {p ds} (input : Digits c.mem p ds)
    (v : Regs) (acc : BitVec 32) (keep : Keep c.args v) (addr : word v 7 = p)
    (sign : word v 1 = 0) (negative : (word v 0).setWidth 32 = acc) :
    ∃ o, ExecWithin image (8 * ds.length + 9) (block 10 Fn.atoi.b10 v c.mem) o ∧ c.Returns o ∧
      o.store = c.mem ∧ word o.values 0 = (-(ds.foldl accum acc)).setWidth 64 := by
  induction input generalizing v acc with
  | endAt read nul =>
    obtain ⟨w, step, k, sg, val⟩ := terminator v c.mem (addr ▸ read) (addr ▸ nul)
    obtain ⟨o, run, post, mem, result⟩ := finish c ret w (keep.trans k) (sg.trans sign)
    exact ⟨o, ExecWithin.step lookup_atoi (N := 4) (by decide) (by decide) step run,
      post, mem, by rw [result, val, negative]; rfl⟩
  | @digitAt ptr d rest read x tail ih =>
    obtain ⟨w, step, k, wp, ws, wa, wd⟩ := digit v c.mem (addr ▸ read) d (addr ▸ x)
    obtain ⟨u, advance, k', up, us, ua⟩ := stage9 w c.mem
    obtain ⟨o, run, post⟩ := ih u (accum acc d) ((keep.trans k).trans k')
      (by rw [up, wp, addr]) (us.trans (ws.trans sign))
      (by rw [ua, wa, negative, wd]; rfl)
    exact ⟨o, (ExecWithin.step lookup_atoi (N := 4) (by decide) (by decide) step
        (ExecWithin.step lookup_atoi (N := 4) (by decide) (by decide) advance run)).mono
        (by simp only [List.length_cons]; omega), post⟩

/-- Decimal argv inputs with at least one digit, including both "1" and "512".
The accumulator and its final negation describe the linked 32-bit arithmetic. -/
theorem within : SatisfiesWithin image "atoi" spec (fun c => 8 * (c.firstDigit :: c.rest).length + 24) := by
  rintro c _ _ ⟨⟨rfl, rfl⟩, ret, input⟩
  change Context at c
  have first : Readable c.mem (word c.args 7) 1 ∧ memLoad c.mem (word c.args 7) 8 = ascii c.firstDigit := by
    cases input with | digitAt r x _ => exact ⟨r, x⟩
  have entry : Thread.enterFn image "atoi" c.args c.mem [] = some (block 0 Fn.atoi.b0 c.args c.mem) := by
    rw [Thread.enterFn_of_func lookup_atoi]; rfl
  obtain ⟨v, s₀, k₀, p₀⟩ := stage0 c.args c.mem
  obtain ⟨w, s₂, k₂, p₂, d₂⟩ := stage2 v c.mem (p₀ ▸ first.1) c.firstDigit (p₀ ▸ first.2)
  obtain ⟨x, s₃, k₃, p₃, d₃⟩ := stage3 w c.mem c.firstDigit d₂
  obtain ⟨y, s₄, k₄, p₄, d₄, sign⟩ := stage4 x c.mem c.firstDigit d₃
  obtain ⟨z, s₅, k₅, p₅, zsign⟩ := stage5 y c.mem c.firstDigit d₄
  obtain ⟨u, s₈, k₈, p₈, usign, zero⟩ := stage8 z c.mem
  obtain ⟨o, run, post⟩ := loop c.toCall ret input u 0
    (((((k₀.trans k₂).trans k₃).trans k₄).trans k₅).trans k₈)
    (p₈.trans (p₅.trans (p₄.trans (p₃.trans (p₂.trans p₀))))) (usign.trans (zsign.trans sign)) zero
  refine ⟨_, o, entry, (ExecWithin.step lookup_atoi (N := 1) (by decide) (by decide) s₀
    (ExecWithin.step lookup_atoi (N := 5) (by decide) (by decide) s₂
    (ExecWithin.step lookup_atoi (N := 2) (by decide) (by decide) s₃
    (ExecWithin.step lookup_atoi (N := 3) (by decide) (by decide) s₄
    (ExecWithin.step lookup_atoi (N := 2) (by decide) (by decide) s₅
    (ExecWithin.step lookup_atoi (N := 2) (by decide) (by decide) s₈ run)))))).mono ?_, post⟩
  change 1 + (5 + (2 + (3 + (2 + (2 + (8 * _ + 9)))))) ≤ 8 * _ + 24
  omega

theorem release_values :
    (-([1] : List (Fin 10)).foldl accum 0 : BitVec 32) = 1 ∧
    (-([5, 1, 2] : List (Fin 10)).foldl accum 0 : BitVec 32) = 512 := by decide

end Atoi
end ProvableZdr.Llama2c
