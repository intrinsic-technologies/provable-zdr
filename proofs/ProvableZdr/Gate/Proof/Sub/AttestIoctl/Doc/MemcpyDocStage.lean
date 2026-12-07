import ProvableZdr.Gate.Contracts.Wire.AttestMemcpyHistory

/-! # The document memcpy: the stages of a dynamic-count copy

`memcpy(0x5510e9, src, n)` with a symbolic `n`. The main proof's `Memcpy.Row` traces one instruction at a
time; `Stage src n r c` says which rows occur after `c` bytes are copied: the seven entry
instructions (`c = 0`), the lead `rep movsb` of `L = min n 7` bytes (the destination is `1 mod 8`),
the `rep movsq` of `Q = (n - L) / 8` words, the tail `rep movsb` of `R = (n - L) % 8` bytes, and the
RET with `c = n`. All of it is pure row arithmetic: `stage_next` (one row), `stage_safe` (the main proof's
`Row.safe`) and `stage_within` (a REP iteration stays inside `[0x5510e9, 0x5510e9 + n)`). -/

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc
open ProvableZdr.Gate.Contracts.Wire Memcpy

/-- The destination `rbx + 0x1030a9` with `rbx = 0x44e040`. -/
abbrev docDst : Nat := 0x5510e9

abbrev W (x : Nat) : BitVec 64 := BitVec.ofNat 64 x

/-- The lead count: `min n ((-dst) & 7)`, and `(-0x5510e9) & 7 = 7`. -/
def leadN (n : Nat) : Nat := min n 7
def wordsN (n : Nat) : Nat := (n - leadN n) / 8
def tailN (n : Nat) : Nat := (n - leadN n) % 8

theorem W_toNat {x : Nat} (h : x < 2^64) : (W x).toNat = x := by
  simp only [W, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h

theorem W_inj {x y : Nat} (hx : x < 2^64) (hy : y < 2^64) (e : W x = W y) : x = y := by
  have := congrArg BitVec.toNat e
  rwa [W_toNat hx, W_toNat hy] at this

theorem W_eq_zero {x : Nat} (hx : x < 2^64) (e : W x = 0) : x = 0 :=
  W_inj hx (by omega) (e.trans (by rfl))

theorem W_add (x y : Nat) : W x + W y = W (x + y) := BitVec.ofNat_add_ofNat ..

theorem W_sub {x y : Nat} (hx : x < 2^64) (le : y ≤ x) : W x - W y = W (x - y) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, W_toNat hx, W_toNat (by omega), W_toNat (by omega)]
  omega

theorem W_shr3 {x : Nat} (hx : x < 2^64) : W x >>> 3 = W (x / 8) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, W_toNat hx, W_toNat (by omega), Nat.shiftRight_eq_div_pow]

theorem W_low3 {x : Nat} (hx : x < 2^64) :
    (((W x).setWidth 32) &&& (7 : BitVec 32)).setWidth 64 = W (x % 8) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_setWidth, W_toNat hx, W_toNat (by omega)]
  have seven : (7 : BitVec 32).toNat = 2^3 - 1 := rfl
  rw [seven, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- The row after `c` copied bytes, apart from the pointers. -/
def StageOp (n : Nat) : Instruction → MemcpyRegs → Bool → Nat → Prop
  | .plain .save, r, _, c => c = 0 ∧ r.dx = W n
  | .plain .low, r, _, c => c = 0 ∧ r.dx = W n ∧ r.ax = W docDst
  | .plain .neg, r, _, c => c = 0 ∧ r.dx = W n ∧ r.r8 = 0x5510e9
  | .plain .align, r, _, c => c = 0 ∧ r.dx = W n ∧ r.r8 = 0xffaaef17
  | .plain .cmp, r, _, c => c = 0 ∧ r.dx = W n ∧ r.r8 = 7
  | .plain .choose, r, k, c => c = 0 ∧ r.dx = W n ∧ r.r8 = 7 ∧ k = decide (n < 7)
  | .plain .leadCount, r, _, c => c = 0 ∧ r.dx = W n ∧ r.r8 = W (leadN n)
  | .moves .lead, r, _, c => c ≤ leadN n ∧ r.dx = W n ∧ r.r8 = W (leadN n) ∧ r.cx = W (leadN n - c)
  | .plain .subtract, r, _, c => c = leadN n ∧ r.dx = W n ∧ r.r8 = W (leadN n)
  | .plain .wordCount, r, _, c => c = leadN n ∧ r.dx = W (n - leadN n)
  | .plain .divide, r, _, c => c = leadN n ∧ r.dx = W (n - leadN n) ∧ r.cx = W (n - leadN n)
  | .moves .words, r, _, c => ∃ k ≤ wordsN n, c = leadN n + 8 * k ∧ r.dx = W (n - leadN n) ∧
      r.cx = W (wordsN n - k)
  | .plain .remainder, r, _, c => c = leadN n + 8 * wordsN n ∧ r.dx = W (n - leadN n)
  | .plain .tailCount, r, _, c => c = leadN n + 8 * wordsN n ∧ r.dx = W (tailN n)
  | .moves .tail, r, _, c => ∃ k ≤ tailN n, c = leadN n + 8 * wordsN n + k ∧ r.cx = W (tailN n - k)
  | .ret, _, _, c => c = n

/-- The row `r` after `c` copied bytes of `memcpy(0x5510e9, src, n)`. -/
def Stage (src n : Nat) (r : Row) (c : Nat) : Prop :=
  r.regs.si = W (src + c) ∧ r.regs.di = W (docDst + c) ∧ StageOp n r.op r.regs r.carry c

/-- The bytes one row copies. -/
def Row.adv (r : Row) : Nat :=
  match r.op with
  | .moves p => if r.regs.cx = 0 then 0 else p.width
  | _ => 0

theorem split_n (n : Nat) : leadN n + 8 * wordsN n + tailN n = n := by
  simp only [leadN, wordsN, tailN]; omega

theorem stage_le {src n : Nat} {r : Row} {c : Nat} (st : Stage src n r c) : c ≤ n := by
  obtain ⟨op, regs, k⟩ := r
  obtain ⟨-, -, so⟩ := st
  have hs := split_n n
  have hl : leadN n ≤ n := by unfold leadN; omega
  cases op with
  | ret => exact Nat.le_of_eq so
  | plain o => cases o <;> simp only [StageOp] at so <;> omega
  | moves p =>
    cases p <;> simp only [StageOp] at so
    · omega
    · obtain ⟨k, hk, rfl, -⟩ := so; omega
    · obtain ⟨k, hk, rfl, -⟩ := so; omega

/-- A nonempty REP iteration of a stage stays inside the copy. -/
theorem stage_within {src n : Nat} {r : Row} {c : Nat} {p : MemcpyPart} (hn : n < 2^64)
    (st : Stage src n r c) (op : r.op = .moves p) (nz : r.regs.cx ≠ 0) : c + p.width ≤ n := by
  obtain ⟨op', regs, k⟩ := r
  obtain ⟨-, -, so⟩ := st
  change op' = .moves p at op
  subst op
  change regs.cx ≠ 0 at nz
  have hs := split_n n
  have hl : leadN n ≤ n := by unfold leadN; omega
  cases p with
  | lead =>
    obtain ⟨hc, -, -, cx⟩ := so
    rw [cx] at nz
    have : leadN n - c ≠ 0 := fun z => nz (by rw [z]; rfl)
    change c + 1 ≤ n; omega
  | words =>
    obtain ⟨k, hk, rfl, -, cx⟩ := so
    rw [cx] at nz
    have : wordsN n - k ≠ 0 := fun z => nz (by rw [z]; rfl)
    change leadN n + 8 * k + 8 ≤ n; omega
  | tail =>
    obtain ⟨k, hk, rfl, cx⟩ := so
    rw [cx] at nz
    have : tailN n - k ≠ 0 := fun z => nz (by rw [z]; rfl)
    change leadN n + 8 * wordsN n + k + 1 ≤ n; omega

/-- The main proof's `Row.safe`: every nonempty iteration writes inside the gate BSS. -/
theorem stage_safe {src n : Nat} {r : Row} {c : Nat} (hn : n < 0x363a) (st : Stage src n r c) :
    r.safe = true := by
  cases op : r.op with
  | plain o => simp [Row.safe, op]
  | ret => simp [Row.safe, op]
  | moves p =>
    simp only [Row.safe, op]
    apply decide_eq_true
    intro nz
    have w := stage_within (by omega) st op nz
    have hd : docDst = 0x5510e9 := rfl
    have : p.width ≤ 8 := by cases p <;> decide
    rw [st.2.1, W_toNat (by omega)]
    omega

private theorem moves_next_regs (r : MemcpyRegs) (p : MemcpyPart) (k : Bool) (nz : r.cx ≠ 0) :
    (Row.next ⟨.moves p, r, k⟩) = ⟨if r.cx - 1 = 0 then afterRepeat p else .moves p,
      ⟨r.ax, r.cx - 1, r.dx, r.si + BitVec.ofNat 64 p.width, r.di + BitVec.ofNat 64 p.width, r.r8⟩,
      false⟩ := by
  simp only [Row.next, nz, ↓reduceIte]

private theorem moves_next_zero (r : MemcpyRegs) (p : MemcpyPart) (k : Bool) (z : r.cx = 0) :
    (Row.next ⟨.moves p, r, k⟩) = ⟨afterRepeat p, r, false⟩ := by
  simp only [Row.next, z, ↓reduceIte]

/-- One row of the copy keeps it in a stage. -/
theorem stage_next {src n : Nat} {r : Row} {c : Nat} (hn : n < 0x363a) (hs : src + n < 2^64)
    (st : Stage src n r c) (other : r.op ≠ .ret) : Stage src n r.next (c + Row.adv r) := by
  have le := stage_le st
  have split := split_n n
  have hl : leadN n ≤ n := by unfold leadN; omega
  obtain ⟨op, regs, k⟩ := r
  obtain ⟨si, di, so⟩ := st
  change regs.si = _ at si
  change regs.di = _ at di
  cases op with
  | ret => exact (other rfl).elim
  | plain o =>
    have adv : Row.adv ⟨.plain o, regs, k⟩ = 0 := rfl
    rw [adv, Nat.add_zero]
    cases o <;> simp only [StageOp] at so
    · -- save → low
      obtain ⟨rfl, dx⟩ := so
      exact ⟨si, di, rfl, dx, show regs.di = _ by simpa using di⟩
    · -- low → neg
      obtain ⟨rfl, dx, ax⟩ := so
      refine ⟨si, di, rfl, dx, ?_⟩
      change (regs.ax.setWidth 32).setWidth 64 = _
      rw [ax]; decide
    · -- neg → align
      obtain ⟨rfl, dx, r8⟩ := so
      refine ⟨si, di, rfl, dx, ?_⟩
      change (-(regs.r8.setWidth 32)).setWidth 64 = _
      rw [r8]; decide
    · -- align → cmp
      obtain ⟨rfl, dx, r8⟩ := so
      refine ⟨si, di, rfl, dx, ?_⟩
      change ((regs.r8.setWidth 32) &&& 7).setWidth 64 = _
      rw [r8]; decide
    · -- cmp → choose
      obtain ⟨rfl, dx, r8⟩ := so
      refine ⟨si, di, rfl, dx, r8, ?_⟩
      change decide (regs.dx.toNat < regs.r8.toNat) = _
      rw [dx, r8, W_toNat (by omega)]
      rfl
    · -- choose → leadCount
      obtain ⟨rfl, dx, r8, carry⟩ := so
      refine ⟨si, di, rfl, dx, ?_⟩
      change (if k then regs.dx else regs.r8) = _
      rw [carry, dx, r8]
      unfold leadN
      by_cases small : n < 7
      · rw [decide_eq_true small, if_pos rfl, Nat.min_eq_left (by omega)]
      · rw [decide_eq_false small]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [Nat.min_eq_right (by omega)]; rfl
    · -- leadCount → lead
      obtain ⟨rfl, dx, r8⟩ := so
      exact ⟨si, di, Nat.zero_le _, dx, r8, r8.trans (by rw [Nat.sub_zero])⟩
    · -- subtract → wordCount
      obtain ⟨rfl, dx, r8⟩ := so
      refine ⟨si, di, rfl, ?_⟩
      change regs.dx - regs.r8 = _
      rw [dx, r8, W_sub (by omega) hl]
    · -- wordCount → divide
      obtain ⟨rfl, dx⟩ := so
      exact ⟨si, di, rfl, dx, dx⟩
    · -- divide → words
      obtain ⟨rfl, dx, cx⟩ := so
      refine ⟨si, di, 0, Nat.zero_le _, by omega, dx, ?_⟩
      change regs.cx >>> 3 = _
      rw [cx, W_shr3 (by omega)]; rfl
    · -- remainder → tailCount
      obtain ⟨rfl, dx⟩ := so
      refine ⟨si, di, rfl, ?_⟩
      change ((regs.dx.setWidth 32) &&& 7).setWidth 64 = _
      rw [dx, W_low3 (by omega)]; rfl
    · -- tailCount → tail
      obtain ⟨rfl, dx⟩ := so
      exact ⟨si, di, 0, Nat.zero_le _, by omega, dx.trans (by rw [Nat.sub_zero])⟩
  | moves p =>
    by_cases z : regs.cx = 0
    · have adv : Row.adv ⟨.moves p, regs, k⟩ = 0 := by
        show (if regs.cx = 0 then 0 else p.width) = 0
        rw [if_pos z]
      rw [adv, Nat.add_zero, moves_next_zero regs p k z]
      refine ⟨si, di, ?_⟩
      cases p with
      | lead =>
        obtain ⟨hc, dx, r8, cx⟩ := so
        have : leadN n - c = 0 := W_eq_zero (by omega) (cx.symm.trans z)
        exact ⟨by omega, dx, r8⟩
      | words =>
        obtain ⟨k', hk, rfl, dx, cx⟩ := so
        have : wordsN n - k' = 0 := W_eq_zero (by omega) (cx.symm.trans z)
        exact ⟨by omega, dx⟩
      | tail =>
        obtain ⟨k', hk, rfl, cx⟩ := so
        have : tailN n - k' = 0 := W_eq_zero (by omega) (cx.symm.trans z)
        change _ = n; omega
    · have adv : Row.adv ⟨.moves p, regs, k⟩ = p.width := by
        show (if regs.cx = 0 then 0 else p.width) = p.width
        rw [if_neg z]
      rw [adv, moves_next_regs regs p k z]
      have within := stage_within (r := ⟨.moves p, regs, k⟩) (by omega) ⟨si, di, so⟩ rfl z
      refine ⟨?_, ?_, ?_⟩
      · change regs.si + _ = _
        rw [si, W_add, Nat.add_assoc]
      · change regs.di + _ = _
        rw [di, W_add, Nat.add_assoc]
      cases p with
      | lead =>
        obtain ⟨hc, dx, r8, cx⟩ := so
        have pos : leadN n - c ≠ 0 := fun e => z (by rw [cx, e]; rfl)
        have dec : regs.cx - 1 = W (leadN n - (c + 1)) := by
          rw [cx, show (1 : BitVec 64) = W 1 from rfl, W_sub (x := leadN n - c) (y := 1) (by omega) (by omega)]
          congr 1 <;> omega
        change StageOp n (if regs.cx - 1 = 0 then afterRepeat .lead else .moves .lead)
          ⟨regs.ax, regs.cx - 1, regs.dx, _, _, regs.r8⟩ false (c + 1)
        by_cases last : regs.cx - 1 = 0
        · rw [if_pos last]
          have : leadN n - (c + 1) = 0 := W_eq_zero (by omega) (dec.symm.trans last)
          exact ⟨by omega, dx, r8⟩
        · rw [if_neg last]
          exact ⟨by omega, dx, r8, dec⟩
      | words =>
        obtain ⟨k', hk, rfl, dx, cx⟩ := so
        have pos : wordsN n - k' ≠ 0 := fun e => z (by rw [cx, e]; rfl)
        have dec : regs.cx - 1 = W (wordsN n - (k' + 1)) := by
          rw [cx, show (1 : BitVec 64) = W 1 from rfl, W_sub (x := wordsN n - k') (y := 1) (by omega) (by omega)]
          congr 1 <;> omega
        change StageOp n (if regs.cx - 1 = 0 then afterRepeat .words else .moves .words)
          ⟨regs.ax, regs.cx - 1, regs.dx, _, _, regs.r8⟩ false (leadN n + 8 * k' + 8)
        by_cases last : regs.cx - 1 = 0
        · rw [if_pos last]
          have : wordsN n - (k' + 1) = 0 := W_eq_zero (by omega) (dec.symm.trans last)
          exact ⟨by omega, dx⟩
        · rw [if_neg last]
          exact ⟨k' + 1, by omega, by omega, dx, dec⟩
      | tail =>
        obtain ⟨k', hk, rfl, cx⟩ := so
        have pos : tailN n - k' ≠ 0 := fun e => z (by rw [cx, e]; rfl)
        have dec : regs.cx - 1 = W (tailN n - (k' + 1)) := by
          rw [cx, show (1 : BitVec 64) = W 1 from rfl, W_sub (x := tailN n - k') (y := 1) (by omega) (by omega)]
          congr 1 <;> omega
        change StageOp n (if regs.cx - 1 = 0 then afterRepeat .tail else .moves .tail)
          ⟨regs.ax, regs.cx - 1, regs.dx, _, _, regs.r8⟩ false (leadN n + 8 * wordsN n + k' + 1)
        by_cases last : regs.cx - 1 = 0
        · rw [if_pos last]
          have : tailN n - (k' + 1) = 0 := W_eq_zero (by omega) (dec.symm.trans last)
          change _ = n; omega
        · rw [if_neg last]
          exact ⟨k' + 1, by omega, by omega, dec⟩

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc
