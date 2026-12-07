import ProvableZdr.Llama2c.Img.Evals338
import ProvableZdr.Llama2c.Musl.Fn.Bsearch
namespace ProvableZdr.Llama2c.Bsearch
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

set_option maxRecDepth 8192 in
private theorem lookup : image.func "bsearch" = some (Fn.bsearch.ir place_bsearch) :=
  Image.ofList_func (code := code) namesNodup (e := ⟨Fn.bsearch.fn, place_bsearch⟩)
    (i := entries.findIdx (fun e => e.fn.name == "bsearch")) rfl

structure TableView where
  base : BitVec 64
  words : Nat → List UInt8
  size : Nat
  key : List UInt8
  keyPtr : BitVec 64
  sp : BitVec 64

def TableView.cell (t : TableView) (i : Nat) := BitVec.ofNat 64 i * 16 + t.base

def TableView.pcRange (t : TableView) : Range := (t.sp-8, 8)

/-- Memory layout at the top of the loop, after the caller's registers have
been saved. The comparator return-address push may reuse just one word. -/
structure Layout (t : TableView) (m : KernelData) : Prop where
  keySlot : Readable m (t.sp+8) 8
  storedKey : memLoad m (t.sp+8) 64 = t.keyPtr
  keyApart : Apart m (t.sp+8) 8 (t.sp-8) 8
  readPC : Readable m (t.sp-8) 8
  writePC : Writable code m (t.sp-8) 8
  key : Operand m t.keyPtr t.key
  keySeparation : separated m t.keyPtr t.key t.pcRange
  element : ∀ i < t.size, Operand m (t.cell i) (t.words i)
  separation : ∀ i < t.size, separated m (t.cell i) (t.words i) t.pcRange
  sorted : ∀ i j, i ≤ j → j < t.size → t.words i ≤ t.words j

private theorem Layout.kept {t m m'} (a : Layout t m) (k : KeptBytes m m' [t.pcRange]) : Layout t m' := by
  have sep {p bs} (arg : Operand m p bs) (s : separated m p bs t.pcRange) :
      separated m' p bs t.pcRange := by
    have eq := k.load (n := 64) arg.ptr.1 (by simpa using s.1)
    exact ⟨Apart.of_space' k.space s.1, by rw [eq]; exact Apart.of_space' k.space s.2⟩
  exact ⟨k.readable a.keySlot, (k.load (n := 64) a.keySlot.1 (by simpa [TableView.pcRange] using a.keyApart)).trans a.storedKey,
    Apart.of_space' k.space a.keyApart, k.readable a.readPC, k.writable a.writePC,
    a.key.kept k (by simpa using a.keySeparation), sep a.key a.keySeparation,
    fun i hi => (a.element i hi).kept k (by simpa using a.separation i hi),
    fun i hi => sep (a.element i hi) (a.separation i hi), a.sorted⟩

structure LoopRegs (t : TableView) (v : Regs) (lo n : Nat) : Prop where
  base : word v 12 = t.cell lo
  count : (word v 3).toNat = n
  sp : word v 4 = t.sp
  width : word v 13 = 16
  comparator : word v 15 = 0x401560

def Result (t : TableView) (lo n : Nat) (value : BitVec 64) : Prop :=
  (value = 0 ∧ ∀ i, lo ≤ i → i < lo+n → t.key ≠ t.words i) ∨
  ∃ i, lo ≤ i ∧ i < lo+n ∧ value = t.cell i ∧ t.key = t.words i

private theorem Result.left {t lo n value m} (h : Result t lo (n/2) value)
    (a : Layout t m) (lt : t.key < t.words (lo+n/2)) (bound : lo+n ≤ t.size) : Result t lo n value := by
  rcases h with ⟨z, absent⟩ | ⟨i, low, high, cell, eq⟩
  · refine Or.inl ⟨z, fun i il ih eq => ?_⟩
    by_cases h : i < lo+n/2
    · exact absent i il h eq
    · have no := a.sorted (lo+n/2) i (by omega) (by omega)
      rw [← eq] at no
      exact no lt
  · exact Or.inr ⟨i, low, by omega, cell, eq⟩

private theorem Result.right {t lo n value m} (h : Result t (lo+n/2+1) (n-1-n/2) value)
    (a : Layout t m) (lt : t.words (lo+n/2) < t.key) (hn : 0 < n) (bound : lo+n ≤ t.size) : Result t lo n value := by
  rcases h with ⟨z, absent⟩ | ⟨i, low, high, cell, eq⟩
  · refine Or.inl ⟨z, fun i il ih eq => ?_⟩
    by_cases h : i ≤ lo+n/2
    · have no := a.sorted i (lo+n/2) h (by omega)
      rw [← eq] at no
      exact no lt
    · exact absent i (by omega) (by omega) eq
  · exact Or.inr ⟨i, by omega, by omega, cell, eq⟩

private theorem test (v : Regs) (m : KernelData) (s : List (Frame KernelData)) :
    ∃ w, (block 2 Fn.bsearch.b2 v m s).blockStep image = .next
      (if word v 3 = 0 then block 7 Fn.bsearch.b7 w m s else block 3 Fn.bsearch.b3 w m s) ∧ Keep v w := by
  rw [Thread.blockStep_enter lookup, Fn.bsearch.b2_eval]
  simp only [BitVec.and_self, testFlags, Option.getD_some, beq_iff_eq, word]
  by_cases h : v[3].get 64 = 0
  all_goals
    simp only [h, ↓reduceIte, Thread.transfer_jump_local, Thread.enter_of_func lookup,
      Fn.bsearch.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    exact ⟨_, rfl, Keep.refl _⟩

private theorem miss (v : Regs) (m : KernelData) (s : List (Frame KernelData)) :
    ∃ w, StepsLe image 1 (block 7 Fn.bsearch.b7 v m s) (block 8 Fn.bsearch.b8 w m s) ∧
      word w 5 = 0 ∧ word w 4 = word v 4 ∧ savedControls w = savedControls v := by
  refine ⟨?_, StepsLe.blockAt lookup ?step (by decide : max 1 (Fn.bsearch.counts 7).length ≤ 1), ?_⟩
  case step =>
    rw [Thread.blockStep_enter lookup, Fn.bsearch.b7_eval]
    simp only [Thread.transfer_jump_local, Thread.enter_of_func lookup, Fn.bsearch.ir,
      Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  exact ⟨rfl,rfl,rfl⟩

private theorem LoopRegs.keep {t v w lo n} (r : LoopRegs t v lo n) (k : Keep v w) : LoopRegs t w lo n := by
  obtain ⟨k3, k4, _, k12, k13, _, k15, _⟩ := k
  exact ⟨(congrArg (Value.get 64) k12).trans r.base, (congrArg (fun v : Value => (v.get 64).toNat) k3).trans r.count,
    (congrArg (Value.get 64) k4).trans r.sp, (congrArg (Value.get 64) k13).trans r.width,
    (congrArg (Value.get 64) k15).trans r.comparator⟩

private theorem TableView.cell_add (t : TableView) (lo j : Nat) :
    t.cell (lo+j) = BitVec.ofNat 64 j * 16 + t.cell lo := by
  simp only [TableView.cell, BitVec.ofNat_add, BitVec.add_mul]
  ac_rfl

def LoopExit (t : TableView) (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (lo n steps : Nat) := ∃ w k, StepsLe image steps (block 2 Fn.bsearch.b2 v m s) (block 8 Fn.bsearch.b8 w k s) ∧
    Result t lo n (word w 5) ∧ word w 4 = t.sp ∧ savedControls w = savedControls v ∧ KeptBytes m k [t.pcRange]

/-- For every nondecreasing table, finish the entire midpoint loop with either a matching
element address or zero and a proof that the key is absent. 2^depth bounds the window size.
Every probe runs the actual compare_tokens. -/
theorem search_loop (t : TableView) (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (lo n depth : Nat) (a : Layout t m) (r : LoopRegs t v lo n) (bound : lo+n ≤ t.size) (small : n < 2^depth) :
    LoopExit t v m s lo n (3 + depth * (7*t.key.length+36)) := by
  induction depth generalizing v m lo n with
  | zero =>
    have z : n = 0 := by simpa using small
    subst n
    have empty : word v 3 = 0 := BitVec.eq_of_toNat_eq r.count
    obtain ⟨u, step, keep⟩ := test v m s
    rw [ite_eq_left empty] at step
    obtain ⟨w, done_, val, sp, ctrl⟩ := miss u m s
    exact ⟨w,m,((StepsLe.blockAt lookup step (by decide : max 1 (Fn.bsearch.counts 2).length ≤ 2)).trans done_).mono (by simp),
      Or.inl ⟨val, by omega⟩, sp.trans ((congrArg (Value.get 64) keep.2.1).trans r.sp),
      ctrl.trans keep.2.2.2.2.2.2.2, KeptBytes.refl _ _⟩
  | succ d ih =>
    obtain ⟨u, step, keep⟩ := test v m s
    have ru := r.keep keep
    have ctrl : savedControls u = savedControls v := keep.2.2.2.2.2.2.2
    by_cases empty : word v 3 = 0
    · rw [ite_eq_left empty] at step
      obtain ⟨w, done_, val, sp, kept⟩ := miss u m s
      have z : n = 0 := by rw [←r.count, empty]; rfl
      subst n
      exact ⟨w,m,((StepsLe.blockAt lookup step (by decide : max 1 (Fn.bsearch.counts 2).length ≤ 2)).trans done_).mono (by omega),
        Or.inl ⟨val, by omega⟩, sp.trans ru.sp, kept.trans ctrl, KeptBytes.refl _ _⟩
    · rw [ite_eq_right empty] at step
      have nonzero : word u 3 ≠ 0 := by unfold word; rw [keep.1]; exact empty
      have pos : 0 < n := by
        rw [←ru.count]; exact Nat.pos_of_ne_zero (fun z => nonzero (BitVec.eq_of_toNat_eq z))
      obtain ⟨half, rem, _, _⟩ := halves nonzero
      rw [ru.count] at half rem
      let i := lo+n/2
      have inside : i < t.size := by unfold i; omega
      have mid : midpoint u = t.cell i := by
        rw [midpoint, ru.width, ru.base, t.cell_add lo (n/2)]
        exact congrArg (fun x : BitVec 64 => x*16+t.cell lo) (by rw [←half]; simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq])
      have hs := probe u m s t.key (t.words i) ru.comparator (by rw [ru.sp]; exact a.keySlot)
        (by rw [ru.sp]; exact a.readPC) (by rw [ru.sp]; exact a.writePC)
        (by rw [ru.sp,a.storedKey]; exact a.key) (by rw [mid]; exact a.element i inside)
        (by rw [ru.sp,a.storedKey]; exact a.keySeparation) (by rw [mid,ru.sp]; exact a.separation i inside)
      obtain ⟨w, probe_, after, lt, eq⟩ := hs
      have step0 := (StepsLe.blockAt lookup step (by decide : max 1 (Fn.bsearch.counts 2).length ≤ 2)).trans probe_
      have cmpBound := TokenOrder.prefix_bound t.key (t.words i)
      have k : KeptBytes m (pushed u m) [t.pcRange] := by
        unfold pushed; rw [ru.sp]; exact KeptBytes.store _ _ _
      have aw := a.kept k
      have ctl := after.control.trans ctrl
      have stack := after.stack.trans ru.sp
      by_cases same : t.key = t.words i
      · obtain ⟨z, done_, regs⟩ := hit w _ s (eq.mpr same)
        exact ⟨z,_,(step0.trans done_).mono (by rw [Nat.succ_mul d (7*t.key.length+36)]; omega),
          Or.inr ⟨i, by unfold i; omega, by unfold i; omega,
            (congrArg (Value.get 64) regs.2.2.1).trans (after.pivot.trans mid), same⟩,
          (congrArg (Value.get 64) regs.2.1).trans stack, regs.2.2.2.2.2.2.2.trans ctl, k⟩
      · have go {lo' n' steps z base cnt} (b : StepsLe image steps (block 4 Fn.bsearch.b4 w (pushed u m) s)
            (block 2 Fn.bsearch.b2 z (pushed u m) s)) (win : Window w z base cnt) (cost : steps ≤ 7)
            (base' : base = t.cell lo') (cnt' : cnt.toNat = n') (bd : lo'+n' ≤ t.size) (lt' : n' < 2^d)
            (restore : ∀ ptr, Result t lo' n' ptr → Result t lo n ptr) :
            LoopExit t v m s lo n (3+(d+1)*(7*t.key.length+36)) := by
          have rz : LoopRegs t z lo' n' := ⟨win.origin.trans base', (congrArg BitVec.toNat win.remaining).trans cnt',
            win.stack.trans stack, win.width.trans (after.width.trans ru.width), win.comparator.trans (after.comparator.trans ru.comparator)⟩
          obtain ⟨last, m', tail_, res, sp, control, kept⟩ := ih z _ lo' n' aw rz bd lt'
          exact ⟨last,m', ((step0.trans b).trans tail_).mono (by rw [Nat.succ_mul d (7*t.key.length+36)]; omega),
            restore _ res, sp, control.trans (win.control.trans ctl),
            k.absorb kept (by simpa [TableView.pcRange] using a.readPC.1)⟩
        rw [Nat.pow_succ] at small
        by_cases less : t.key < t.words i
        · obtain ⟨z, b, win⟩ := left w _ s (lt.mpr less)
          exact go b win (by decide) (after.base.trans ru.base) ((congrArg BitVec.toNat after.half).trans half)
            (by omega) (by omega) (fun _ res => res.left a less bound)
        · have gt : t.words i < t.key := (List.le_iff_lt_or_eq.mp less).resolve_right (Ne.symm same)
          obtain ⟨z, b, win⟩ := right w _ s (fun nn => less (lt.mp nn)) (fun zz => same (eq.mp zz))
          have addr : word w 5 + word w 13 = t.cell (i+1) := by
            rw [after.pivot, mid, after.width, ru.width, t.cell_add i 1]
            exact BitVec.add_comm ..
          have ct : (word w 3 - 1 - word w 14).toNat = n-1-n/2 := by rw [after.count,after.half]; exact rem
          exact go b win (by decide) addr ct (by unfold i; omega) (by omega) (fun _ res => res.right a gt pos bound)

/-- The 32,000-entry release vocabulary takes at most fifteen probes. -/
theorem release_loop (t : TableView) (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (size : t.size = 32000) (a : Layout t m) (r : LoopRegs t v 0 32000) :
    LoopExit t v m s 0 32000 (3 + 15*(7*t.key.length+36)) :=
  search_loop t v m s 0 32000 15 a r (by rw [size]; decide) (by decide)

end ProvableZdr.Llama2c.Bsearch
