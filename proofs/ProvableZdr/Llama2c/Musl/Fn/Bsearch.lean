import ProvableZdr.Llama2c.Img.Evals338
import X86Proofs.Refine.Lemma.Norm
import ProvableZdr.Llama2c.Musl.Fn.TokenOrder

namespace ProvableZdr.Llama2c
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img


namespace Bsearch

set_option maxRecDepth 8192 in
private theorem lookup_bsearch : image.func "bsearch" = some (Fn.bsearch.ir place_bsearch) :=
  Image.ofList_func (code := code) namesNodup (e := ⟨Fn.bsearch.fn, place_bsearch⟩)
    (i := entries.findIdx (fun e => e.fn.name == "bsearch")) rfl

noncomputable abbrev block (b : Nat) (body : Placement → Body KernelData) (v : Regs) (m : KernelData)
    (stack : List (Frame KernelData)) : Thread KernelData :=
  ⟨"bsearch", b, 0, ⟨v, body place_bsearch, m⟩, stack⟩

/-- A TokenIndex and its string in the same machine store. -/
structure Operand (m : KernelData) (cell : BitVec 64) (bytes : List UInt8) : Prop where
  ptr : Readable m cell 8
  str : CString m (memLoad m cell 64) bytes

/-- Both the TokenIndex pointer field and the entire NUL-terminated string survive writes to this range. -/
def separated (m : KernelData) (cell : BitVec 64) (bytes : List UInt8) (r : Range) : Prop :=
  Apart m cell 8 r.1 r.2 ∧ Apart m (memLoad m cell 64) (bytes.length+1) r.1 r.2

theorem Operand.kept {m m' cell bs W} (op : Operand m cell bs) (k : KeptBytes m m' W)
    (sep : ∀ r ∈ W, separated m cell bs r) : Operand m' cell bs := by
  have ptr := k.load (n := 64) op.ptr.1 (fun r hr => (sep r hr).1)
  refine ⟨k.readable op.ptr, ?_⟩
  rw [ptr]
  obtain ⟨nz, rd, data⟩ := op.str
  refine ⟨nz, k.readable rd, ?_⟩
  intro i hi
  have lt : i < bs.length+1 := by simpa using hi
  have addr := toNat_add_ofNat rd.1 lt
  have byte : Readable m (memLoad m cell 64 + BitVec.ofNat 64 i) 1 := rd.sub (by omega) (by omega)
  rw [k.load byte.1 (fun r hr => ((sep r hr).2.symm.sub rd.1 (by omega) (by omega)).symm)]
  exact data i hi

def midpoint (v : Regs) : BitVec 64 := (word v 3 >>> 1) * word v 13 + word v 12
def pushed (v : Regs) (m : KernelData) : KernelData := memStore m (word v 4-8) (0x40c064 : BitVec 64)

structure After (v w : Regs) : Prop where
  count : word w 3 = word v 3
  stack : word w 4 = word v 4
  pivot : word w 5 = midpoint v
  base : word w 12 = word v 12
  width : word w 13 = word v 13
  half : word w 14 = word v 3 >>> 1
  comparator : word w 15 = word v 15
  control : savedControls w = savedControls v

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
/-- Execute the midpoint arithmetic, indirect call, byte comparison and checked
return from the measured compare_tokens under any calling stack. -/
theorem probe (v : Regs) (m : KernelData) (stack : List (Frame KernelData)) (xs ys : List UInt8)
    (target : word v 15 = 0x401560) (keySlot : Readable m (word v 4 + 8) 8)
    (stackRead : Readable m (word v 4 - 8) 8) (stackWrite : Writable code m (word v 4 - 8) 8)
    (key : Operand m (memLoad m (word v 4 + 8) 64) xs) (pivot : Operand m (midpoint v) ys)
    (ks : separated m (memLoad m (word v 4 + 8) 64) xs (word v 4 - 8, 8))
    (ps : separated m (midpoint v) ys (word v 4 - 8, 8)) :
    ∃ w, StepsLe image (7 * (TokenOrder.comparison xs ys).1 + 27)
      (block 3 Fn.bsearch.b3 v m stack) (block 4 Fn.bsearch.b4 w (pushed v m) stack) ∧
      After v w ∧ (((word w 0).setWidth 32).toInt < 0 ↔ List.Lex (· < ·) xs ys) ∧
      ((word w 0).setWidth 32 = 0 ↔ xs = ys) := by
  let keyPtr := memLoad m (word v 4 + 8) 64
  let pc : BitVec 64 := 0x40c064
  have pcEq : place_bsearch.pc Fn.bsearch.code 24 = pc := rfl
  have enter : ∃ u, (block 3 Fn.bsearch.b3 v m stack).blockStep image =
      .ofOption (Thread.enterFn image "compare_tokens" u (pushed v m) (.call "bsearch" 4 (some ⟨64,pc⟩) :: stack)) ∧
      word u 7 = keyPtr ∧ word u 6 = midpoint v ∧ word u 4 = word v 4 - 8 ∧
      word u 3 = word v 3 ∧ word u 5 = midpoint v ∧ word u 12 = word v 12 ∧ word u 13 = word v 13 ∧
      word u 14 = word v 3 >>> 1 ∧ word u 15 = word v 15 ∧ savedControls u = savedControls v := by
    rw [Thread.blockStep_enter lookup_bsearch, Fn.bsearch.b3_eval]
    dsimp only
    have low : (Value.get 64 v[15]).toNat < Memory.userLimit := by change (word v 15).toNat < _; rw [target]; decide
    erw [ite_eq_left keySlot, ite_eq_left ⟨stackWrite, low⟩, pcEq]
    unfold word at target
    rw [target]
    change ∃ u, Thread.transfer _ _ _ _ (.call _ _) = _ ∧ _
    refine ⟨?_,?called,?_⟩
    case called =>
      erw [Thread.transfer_call_fn]
      have last {n : Nat} (q : Vector Value n) (x : Value) : (q.push x)[Fin.last n] = x :=
        Vector.getElem_push_eq
      simp only [Option.map_some, last]
      rfl
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · unfold word
      rw [Values.getElem_select]
      change Value.get 64 ((_ : Vector Value 73)[57]) = _
      simp (disch := decide) only [Vector.getElem_push_lt,Vector.getElem_push_eq] <;> rfl
    · unfold word
      rw [Values.getElem_select]
      change Value.get 64 ((_ : Vector Value 73)[67]) = _
      simp (disch := decide) only [Vector.getElem_push_lt,Vector.getElem_push_eq] <;> rfl
    · unfold word
      rw [Values.getElem_select]
      change Value.get 64 ((_ : Vector Value 73)[70]) = _
      simp (disch := decide) only [Vector.getElem_push_lt,Vector.getElem_push_eq] <;> rfl
    · unfold word
      rw [Values.getElem_select]
      change Value.get 64 ((_ : Vector Value 73)[3]) = _
      simp (disch := decide) only [Vector.getElem_push_lt] <;> rfl
    · unfold word
      rw [Values.getElem_select]
      change Value.get 64 ((_ : Vector Value 73)[65]) = _
      simp (disch := decide) only [Vector.getElem_push_lt,Vector.getElem_push_eq] <;> rfl
    · unfold word
      rw [Values.getElem_select]
      change Value.get 64 ((_ : Vector Value 73)[12]) = _
      simp (disch := decide) only [Vector.getElem_push_lt] <;> rfl
    · unfold word
      rw [Values.getElem_select]
      change Value.get 64 ((_ : Vector Value 73)[13]) = _
      simp (disch := decide) only [Vector.getElem_push_lt] <;> rfl
    · unfold word
      rw [Values.getElem_select]
      change Value.get 64 ((_ : Vector Value 73)[59]) = _
      simp (disch := decide) only [Vector.getElem_push_lt,Vector.getElem_push_eq] <;> rfl
    · unfold word
      rw [Values.getElem_select]
      change Value.get 64 ((_ : Vector Value 73)[15]) = _
      simp (disch := decide) only [Vector.getElem_push_lt] <;> rfl
    · apply savedControls_of_eq
      · rw [Values.getElem_select]
        change Value.get 64 ((_ : Vector Value 73)[53]) = _
        simp (disch := decide) only [Vector.getElem_push_lt]
      · rw [Values.getElem_select]
        change Prelude.Execution.CallingConvention.mxcsrControlBits (Value.get 32 ((_ : Vector Value 73)[39])) = _
        simp (disch := decide) only [Vector.getElem_push_lt]
  obtain ⟨u, call_, uk, up, sp, n, bp, base, width, half, cmp, controls⟩ := enter
  let ctx : TokenOrder.Context := ⟨⟨u, pushed v m⟩, xs, ys⟩
  have saved : ctx.ret = pc := by
    change memLoad (pushed v m) (word u 4) 64 = pc
    rw [sp]; exact memLoad_memStore_kernel code m _ (by decide) (by decide) _ stackWrite
  have k : KeptBytes m (pushed v m) [(word v 4 - 8, 8)] := KeptBytes.store _ _ _
  have retain {cell bytes} (op : Operand m cell bytes) (s : separated m cell bytes (word v 4-8, 8)) :
      Operand (pushed v m) cell bytes := op.kept k (by intro r hr; rw [List.mem_singleton] at hr; subst r; exact s)
  have pre : TokenOrder.spec.pre ctx u (pushed v m) := by
    have kop := retain key ks
    have pop := retain pivot ps
    refine ⟨⟨rfl, rfl⟩, ⟨?_, ?_⟩, ?_⟩
    · change Readable (pushed v m) (word u 4) 8; rw [sp]; exact k.readable stackRead
    · change ctx.ret.toNat < _; rw [saved]; decide
    · rw [uk, up]; exact ⟨kop.ptr, pop.ptr, kop.str, pop.str⟩
  obtain ⟨o, ⟨ret, mem, lt, eq⟩, resume⟩ := StepsLe.call TokenOrder.comparator_within lookup_bsearch call_ pre
  have accepted : Frame.accepts (some ⟨64,pc⟩) o.tag = true := by rw [ret.1, saved]; rfl
  have ent : Thread.enter image "bsearch" 4 o.values o.store stack = some (block 4 Fn.bsearch.b4 o.values o.store stack) := by
    simp [Thread.enter_of_func lookup_bsearch, Fn.bsearch.ir]
  have progress := resume _ accepted ent
  rw [mem] at progress
  refine ⟨o.values, progress.mono ?_, ?_, lt, eq⟩
  · change 8 + (7 * (TokenOrder.comparison xs ys).1 + 18 + 1) ≤ _
    omega
  · obtain ⟨_, endSp, k3, k5, k12, k13, k14, k15, ctrl⟩ := ret
    refine ⟨k3.trans n, ?_, k5.trans bp, k12.trans base, k13.trans width, k14.trans half, k15.trans cmp, ctrl.trans controls⟩
    change word o.values 4 = word u 4 + 8 at endSp
    rw [endSp, sp, BitVec.sub_add_cancel]

/-- Registers used at the top of the search loop after a comparison. -/
structure Window (before after : Regs) (base count : BitVec 64) : Prop where
  origin : word after 12 = base
  remaining : word after 3 = count
  stack : word after 4 = word before 4
  width : word after 13 = word before 13
  comparator : word after 15 = word before 15
  control : savedControls after = savedControls before

private def cmpWord (v : Regs) := (word v 0).setWidth 32

private theorem branch (v : Regs) (m : KernelData) (s : List (Frame KernelData)) :
    ∃ w, (block 4 Fn.bsearch.b4 v m s).blockStep image = .next
      (if (cmpWord v).toInt < 0 then block 1 Fn.bsearch.b1 w m s else block 5 Fn.bsearch.b5 w m s) ∧
      Keep v w ∧ w[19].truth = decide (cmpWord v = 0) := by
  rw [Thread.blockStep_enter lookup_bsearch, Fn.bsearch.b4_eval]
  simp only [BitVec.and_self, Refine.testFlags_SF, BitVec.msb_eq_toInt, decide_eq_true_eq]
  simp only [cmpWord, word]
  by_cases h : ((v[0].get 64).setWidth 32).toInt < 0
  all_goals
    simp only [h, ↓reduceIte]
    simp only [Thread.transfer_jump_local, Thread.enter_of_func lookup_bsearch, Fn.bsearch.ir,
      Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    refine ⟨_, rfl, Keep.refl _, ?_⟩
    change (Value.ofBool ((testFlags _).ZF.getD false)).truth = _
    rw [Value.truth_ofBool]
    change (_ == _) = decide (_ = _)
    exact Lean.Grind.beq_eq_decide_eq _ _

/-- Negative comparison returns to the loop with the lower half. -/
theorem left (v : Regs) (m : KernelData) (s : List (Frame KernelData)) (neg : (cmpWord v).toInt < 0) :
    ∃ w, StepsLe image 3 (block 4 Fn.bsearch.b4 v m s) (block 2 Fn.bsearch.b2 w m s) ∧
      Window v w (word v 12) (word v 14) := by
  obtain ⟨u, cond, k, _⟩ := branch v m s
  rw [ite_eq_left neg] at cond
  have jump : ∃ w, (block 1 Fn.bsearch.b1 u m s).blockStep image = .next (block 2 Fn.bsearch.b2 w m s) ∧
      Window v w (word v 12) (word v 14) := by
    rw [Thread.blockStep_enter lookup_bsearch, Fn.bsearch.b1_eval]
    simp only [Thread.transfer_jump_local, Thread.enter_of_func lookup_bsearch, Fn.bsearch.ir,
      Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    obtain ⟨_, sp, _, r12, r13, r14, r15, ctl⟩ := k
    exact ⟨_, rfl, congrArg (Value.get 64) r12, (show word u 14 = word v 14 from congrArg (Value.get 64) r14),
      congrArg (Value.get 64) sp, congrArg (Value.get 64) r13, congrArg (Value.get 64) r15, ctl⟩
  obtain ⟨w, next_, regs⟩ := jump
  exact ⟨w, (StepsLe.blockAt lookup_bsearch cond (by decide : max 1 (Fn.bsearch.counts 4).length ≤ 2)).trans
    (StepsLe.blockAt lookup_bsearch next_ (by decide : max 1 (Fn.bsearch.counts 1).length ≤ 1)), regs⟩

private theorem equalBranch (v : Regs) (m : KernelData) (s : List (Frame KernelData)) :
    ∃ w, (block 5 Fn.bsearch.b5 v m s).blockStep image = .next
      (if v[19].truth then block 8 Fn.bsearch.b8 w m s else block 6 Fn.bsearch.b6 w m s) ∧ Keep v w := by
  rw [Thread.blockStep_enter lookup_bsearch, Fn.bsearch.b5_eval]
  cases h : v[19].truth <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Thread.transfer_jump_local, Thread.enter_of_func lookup_bsearch,
      Fn.bsearch.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some] <;>
    exact ⟨_, rfl, Keep.refl _⟩

/-- Equality selects the saved pivot as the result at the function epilogue. -/
theorem hit (v : Regs) (m : KernelData) (s : List (Frame KernelData)) (eq : cmpWord v = 0) :
    ∃ w, StepsLe image 3 (block 4 Fn.bsearch.b4 v m s) (block 8 Fn.bsearch.b8 w m s) ∧ Keep v w := by
  obtain ⟨u, a, k, flag⟩ := branch v m s
  have nn : ¬ (cmpWord v).toInt < 0 := by rw [eq]; decide
  rw [ite_eq_right nn] at a
  obtain ⟨w, b, kw⟩ := equalBranch u m s
  rw [flag, decide_eq_true eq, ite_eq_left rfl] at b
  exact ⟨w, (StepsLe.blockAt lookup_bsearch a (by decide : max 1 (Fn.bsearch.counts 4).length ≤ 2)).trans
    (StepsLe.blockAt lookup_bsearch b (by decide : max 1 (Fn.bsearch.counts 5).length ≤ 1)), k.trans kw⟩

/-- Positive comparison skips the pivot and narrows the search to the upper half. -/
theorem right (v : Regs) (m : KernelData) (s : List (Frame KernelData)) (nn : ¬ (cmpWord v).toInt < 0)
    (ne : cmpWord v ≠ 0) :
    ∃ w, StepsLe image 7 (block 4 Fn.bsearch.b4 v m s) (block 2 Fn.bsearch.b2 w m s) ∧
      Window v w (word v 5 + word v 13) (word v 3 - 1 - word v 14) := by
  obtain ⟨u, a, k, flag⟩ := branch v m s
  rw [ite_eq_right nn] at a
  obtain ⟨w, b, kw⟩ := equalBranch u m s
  rw [flag, decide_eq_false ne, ite_eq_right (by decide : ¬ false = true)] at b
  have narrow : ∃ z, (block 6 Fn.bsearch.b6 w m s).blockStep image = .next (block 2 Fn.bsearch.b2 z m s) ∧
      Window v z (word v 5 + word v 13) (word v 3 - 1 - word v 14) := by
    rw [Thread.blockStep_enter lookup_bsearch, Fn.bsearch.b6_eval]
    simp only [Thread.transfer_jump_local, Thread.enter_of_func lookup_bsearch, Fn.bsearch.ir,
      Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    obtain ⟨rbx, sp, bp, _, r13, r14, r15, control⟩ := k.trans kw
    refine ⟨_, rfl, ?_, ?_, congrArg (Value.get 64) sp, congrArg (Value.get 64) r13,
      congrArg (Value.get 64) r15, control⟩
    · change _ + _ = word v 5 + word v 13
      unfold word; rw [bp, r13]
    · change _ - 1 - _ = word v 3 - 1 - word v 14
      unfold word; rw [rbx, r14]
  obtain ⟨z, jump, regs⟩ := narrow
  exact ⟨z, ((StepsLe.blockAt lookup_bsearch a (by decide : max 1 (Fn.bsearch.counts 4).length ≤ 2)).trans
    (StepsLe.blockAt lookup_bsearch b (by decide : max 1 (Fn.bsearch.counts 5).length ≤ 1))).trans
    (StepsLe.blockAt lookup_bsearch jump (by decide : max 1 (Fn.bsearch.counts 6).length ≤ 4)), regs⟩

theorem halves {n : BitVec 64} (h : n ≠ 0) :
    (n >>> 1).toNat = n.toNat / 2 ∧ (n-1-(n >>> 1)).toNat = n.toNat - 1 - n.toNat / 2 ∧
    (n >>> 1).toNat < n.toNat ∧ (n-1-(n >>> 1)).toNat < n.toNat := by
  have bound := n.isLt
  have positive : 0 < n.toNat := Nat.pos_of_ne_zero (fun hn => h (BitVec.eq_of_toNat_eq hn))
  have half : (n >>> 1).toNat = n.toNat / 2 := by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have one : (n - 1).toNat = n.toNat - 1 := by
    apply BitVec.toNat_sub_of_not_usubOverflow
    simpa [BitVec.usubOverflow] using (Nat.ne_of_gt positive)
  have remain : (n - 1 - (n >>> 1)).toNat = n.toNat - 1 - n.toNat / 2 := by
    have noBorrow : ¬ (n - (1 : BitVec 64)).usubOverflow (n >>> 1) := by
      simp only [BitVec.usubOverflow, decide_eq_true_eq, one, half]
      omega
    exact (BitVec.toNat_sub_of_not_usubOverflow noBorrow).trans (by erw [one, half])
  exact ⟨half, remain, by rw [half]; omega, by rw [remain]; omega⟩

end Bsearch
end ProvableZdr.Llama2c
