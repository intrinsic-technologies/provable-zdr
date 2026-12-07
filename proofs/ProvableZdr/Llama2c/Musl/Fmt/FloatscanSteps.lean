import ProvableZdr.Llama2c.Img.Evals383
import ProvableZdr.Llama2c.Img.Evals384
import ProvableZdr.Llama2c.Img.Evals385
import ProvableZdr.Llama2c.Img.Evals399
import ProvableZdr.Llama2c.Musl.Fmt.DecfloatZero

/-! The blocks of `__floatscan` executed for `"0"` at double precision: the
precision switch, the prologue and its two CSWTCH table reads, the whitespace
and sign tests, the `infinity` and `nan` prefixes (rejected on the first
byte), the `0x` test, `shunget` and the tail jump into decfloat. -/

namespace ProvableZdr.Llama2c.Musl.Fmt.Floatscan
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img
open ProvableZdr.Llama2c.Musl.Fmt.Decfloat (Fpu Fpu.refl Fpu.trans cmp_ne_zf_64)

set_option maxRecDepth 8192 in
theorem lookup : image.func "__floatscan" = some (Fn.__floatscan.ir place___floatscan) :=
  Image.ofList_func (code := code) namesNodup (e := ⟨Fn.__floatscan.fn, place___floatscan⟩)
    (i := entries.findIdx (fun e => e.fn.name == "__floatscan")) rfl

noncomputable abbrev block (b : Nat) (body : Placement → Body KernelData)
    (v : Regs) (m : KernelData) : Thread KernelData := ⟨"__floatscan", b, 0, ⟨v, body place___floatscan, m⟩, []⟩

/-- The two CSWTCH entries for precision 1: DBL_MANT_DIG and DBL_MIN_EXP - DBL_MANT_DIG. -/
abbrev bitsSlot : BitVec 64 := 0x4146bc
abbrev eminSlot : BitVec 64 := 0x4146ac

theorem bitsAddr : place___floatscan.pc Fn.__floatscan.code 4 + (7 : BitVec 64) +
    BitVec.signExtend 64 (place___floatscan.rel32 Fn.__floatscan.code 0) +
      BitVec.setWidth 64 (1 : BitVec 32) <<< 2 = bitsSlot := by
  decide +kernel
theorem eminAddr : place___floatscan.pc Fn.__floatscan.code 14 + (7 : BitVec 64) +
    BitVec.signExtend 64 (place___floatscan.rel32 Fn.__floatscan.code 1) +
      BitVec.setWidth 64 (1 : BitVec 32) <<< 2 = eminSlot := by
  decide +kernel

/-- The prologue's pushes at the entry stack pointer. -/
def pushStore (v : Regs) (m : KernelData) : KernelData :=
  let b := word v 4 - 8344
  let m := memStore m (b + BitVec.ofNat 64 8336) (word v 15)
  let m := memStore m (b + BitVec.ofNat 64 8328) (word v 14)
  let m := memStore m (b + BitVec.ofNat 64 8320) (word v 13)
  let m := memStore m (b + BitVec.ofNat 64 8312) (word v 12)
  let m := memStore m (b + BitVec.ofNat 64 8304) (word v 5)
  memStore m (b + BitVec.ofNat 64 8296) (word v 3)

/-- All sixteen general-purpose registers. -/
structure Gpr (u v : Regs) : Prop where
  r0 : u[0] = v[0]
  r1 : u[1] = v[1]
  r2 : u[2] = v[2]
  r3 : u[3] = v[3]
  r4 : u[4] = v[4]
  r5 : u[5] = v[5]
  r6 : u[6] = v[6]
  r7 : u[7] = v[7]
  r8 : u[8] = v[8]
  r9 : u[9] = v[9]
  r10 : u[10] = v[10]
  r11 : u[11] = v[11]
  r12 : u[12] = v[12]
  r13 : u[13] = v[13]
  r14 : u[14] = v[14]
  r15 : u[15] = v[15]

theorem Gpr.trans {a b c : Regs} (h₁ : Gpr a b) (h₂ : Gpr b c) : Gpr a c :=
  ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2, h₁.3.trans h₂.3, h₁.4.trans h₂.4, h₁.5.trans h₂.5, h₁.6.trans h₂.6,
    h₁.7.trans h₂.7, h₁.8.trans h₂.8, h₁.9.trans h₂.9, h₁.10.trans h₂.10, h₁.11.trans h₂.11,
    h₁.12.trans h₂.12, h₁.13.trans h₂.13, h₁.14.trans h₂.14, h₁.15.trans h₂.15, h₁.16.trans h₂.16⟩

/-- Precision 1 is in the switch's range. -/
theorem stage0 (v : Regs) (m : KernelData) (h : (word v 6).setWidth 32 = 1) :
    ∃ u, (block 0 Fn.__floatscan.b0 v m).blockStep image = .next (block 1 Fn.__floatscan.b1 u m) ∧
      Gpr u v ∧ Fpu u v := by
  refine ⟨?_, ?step, ?_⟩
  case step =>
    rw [Thread.blockStep_enter lookup, Fn.__floatscan.b0_eval]
    unfold word at h
    rw [h]
    rw [ite_eq_right (by decide)]
    simp only [Thread.transfer_jump_local, Thread.enter_of_func lookup, Fn.__floatscan.ir,
      Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- Six pushes, the two table reads and `sub $0x68, %rsp`. -/
theorem stage1 (v : Regs) (m : KernelData) (w : ∀ k ∈ ([8, 16, 24, 32, 40, 48] : List Nat), Writable code m (word v 4 - BitVec.ofNat 64 k) 8)
    (p : (word v 6).setWidth 32 = 1) (tb : Readable m bitsSlot 4) (te : Readable m eminSlot 4)
    (low : 8344 ≤ (word v 4).toNat) :
    ∃ u, (block 1 Fn.__floatscan.b1 v m).blockStep image = .next (block 2 Fn.__floatscan.b2 u (pushStore v m)) ∧
      word u 4 = word v 4 - 152 ∧ word u 3 = word v 7 ∧ (word u 6).setWidth 32 = 1 ∧ Fpu u v := by
  refine ⟨?_, ?step, ?_⟩
  case step =>
    rw [Thread.blockStep_enter lookup, Fn.__floatscan.b1_eval]
    dsimp only
    simp only [image_code, writable_memStore_iff, readable_memStore_iff]
    unfold word at w p
    erw [ite_eq_left (w 8 (by decide)), ite_eq_left (w 16 (by decide)), ite_eq_left (w 24 (by decide)),
      ite_eq_left (w 32 (by decide)), ite_eq_left (w 40 (by decide)), ite_eq_left (w 48 (by decide))]
    rw [p, bitsAddr, eminAddr, ite_eq_left tb, ite_eq_left te]
    simp only [Thread.transfer_jump_local, Thread.enter_of_func lookup, Fn.__floatscan.ir,
      Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    have a1 : Value.get 64 v[4] - (8 : BitVec 64) = (Value.get 64 v[4] - 8344) + BitVec.ofNat 64 8336 :=
      Region.sub_as_offset (k := 8) (j := 8344) (by decide) (by decide) low
    have a2 : Value.get 64 v[4] - (16 : BitVec 64) = (Value.get 64 v[4] - 8344) + BitVec.ofNat 64 8328 :=
      Region.sub_as_offset (k := 16) (j := 8344) (by decide) (by decide) low
    have a3 : Value.get 64 v[4] - (24 : BitVec 64) = (Value.get 64 v[4] - 8344) + BitVec.ofNat 64 8320 :=
      Region.sub_as_offset (k := 24) (j := 8344) (by decide) (by decide) low
    have a4 : Value.get 64 v[4] - (32 : BitVec 64) = (Value.get 64 v[4] - 8344) + BitVec.ofNat 64 8312 :=
      Region.sub_as_offset (k := 32) (j := 8344) (by decide) (by decide) low
    have a5 : Value.get 64 v[4] - (40 : BitVec 64) = (Value.get 64 v[4] - 8344) + BitVec.ofNat 64 8304 :=
      Region.sub_as_offset (k := 40) (j := 8344) (by decide) (by decide) low
    have a6 : Value.get 64 v[4] - (48 : BitVec 64) = (Value.get 64 v[4] - 8344) + BitVec.ofNat 64 8296 :=
      Region.sub_as_offset (k := 48) (j := 8344) (by decide) (by decide) low
    rw [a1, a2, a3, a4, a5, a6]
    rfl
  exact ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- `rpos != shend`: the first byte is read in place. -/
theorem stage2 (v : Regs) (m : KernelData) (r1 : Readable m (word v 3 + 8) 8) (r2 : Readable m (word v 3 + 184) 8)
    (ne : memLoad m (word v 3 + 8) 64 ≠ memLoad m (word v 3 + 184) 64) :
    ∃ u, (block 2 Fn.__floatscan.b2 v m).blockStep image = .next (block 3 Fn.__floatscan.b3 u m) ∧
      word u 0 = memLoad m (word v 3 + 8) 64 ∧ u[6] = v[6] ∧ u[12] = v[12] ∧ u[3] = v[3] ∧ u[4] = v[4] ∧ Fpu u v := by
  refine ⟨?_, ?step, ?_⟩
  case step =>
    rw [Thread.blockStep_enter lookup, Fn.__floatscan.b2_eval]
    unfold word at r1 r2 ne
    rw [ite_eq_left r1, ite_eq_left r2, ite_eq_right (by rw [cmp_ne_zf_64 _ _ ne]; decide)]
    simp only [Thread.transfer_jump_local, Thread.enter_of_func lookup, Fn.__floatscan.ir,
      Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  exact ⟨rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- `*rpos++` gives '0', which is not whitespace (9..13). -/
theorem stage3 (v : Regs) (m : KernelData) (w : Writable code m (word v 3 + 8) 8) (r : Readable m (word v 0) 1)
    (byte : memLoad (memStore m (word v 3 + 8) (word v 0 + 1)) (word v 0) 8 = 48) :
    ∃ u, (block 3 Fn.__floatscan.b3 v m).blockStep image = .next (block 4 Fn.__floatscan.b4 u (memStore m (word v 3 + 8) (word v 0 + 1))) ∧
      (word u 6).setWidth 32 = 48 ∧ u[12] = v[12] ∧ u[3] = v[3] ∧ u[4] = v[4] ∧ Fpu u v := by
  refine ⟨?_, ?step, ?_⟩
  case step =>
    rw [Thread.blockStep_enter lookup, Fn.__floatscan.b3_eval]
    dsimp only
    simp only [image_code, readable_memStore_iff]
    unfold word at w r byte
    erw [ite_eq_left w, ite_eq_left r]
    rw [byte, ite_eq_right (by decide)]
    simp only [Thread.transfer_jump_local, Thread.enter_of_func lookup, Fn.__floatscan.ir,
      Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  exact ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- Not a space. -/
theorem stage4 (v : Regs) (m : KernelData) (h : (word v 6).setWidth 32 = 48) :
    ∃ u, (block 4 Fn.__floatscan.b4 v m).blockStep image = .next (block 5 Fn.__floatscan.b5 u m) ∧
      u[6] = v[6] ∧ u[12] = v[12] ∧ u[3] = v[3] ∧ u[4] = v[4] ∧ Fpu u v := by
  refine ⟨?_, ?step, ?_⟩
  case step =>
    rw [Thread.blockStep_enter lookup, Fn.__floatscan.b4_eval]
    unfold word at h
    rw [h, ite_eq_right (by decide)]
    simp only [Thread.transfer_jump_local, Thread.enter_of_func lookup, Fn.__floatscan.ir,
      Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  exact ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- Not a sign: `sign = 1`. -/
theorem stage5 (v : Regs) (m : KernelData) (h : (word v 6).setWidth 32 = 48) :
    ∃ u, (block 5 Fn.__floatscan.b5 v m).blockStep image = .next (block 8 Fn.__floatscan.b8 u m) ∧
      u[6] = v[6] ∧ word u 12 = 1 ∧ u[3] = v[3] ∧ u[4] = v[4] ∧ Fpu u v := by
  refine ⟨?_, ?step, ?_⟩
  case step =>
    rw [Thread.blockStep_enter lookup, Fn.__floatscan.b5_eval]
    have e : (Value.get 64 v[6] - 43).setWidth 32 = (Value.get 64 v[6]).setWidth 32 - 43 := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, BitVec.toNat_sub]; omega
    unfold word at h
    rw [e, h, ite_eq_left (by decide)]
    simp only [Thread.transfer_jump_local, Thread.enter_of_func lookup, Fn.__floatscan.ir,
      Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  exact ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- `(c|32) != 'i'`. -/
theorem stage8 (v : Regs) (m : KernelData) (h : (word v 6).setWidth 32 = 48) :
    ∃ u, (block 8 Fn.__floatscan.b8 v m).blockStep image = .next (block 205 Fn.__floatscan.b205 u m) ∧
      u[6] = v[6] ∧ u[12] = v[12] ∧ (word u 0).setWidth 32 = 48 ∧ u[3] = v[3] ∧ u[4] = v[4] ∧ Fpu u v := by
  refine ⟨?_, ?step, ?_⟩
  case step =>
    rw [Thread.blockStep_enter lookup, Fn.__floatscan.b8_eval]
    unfold word at h
    rw [h, ite_eq_left (by decide)]
    simp only [Thread.transfer_jump_local, Thread.enter_of_func lookup, Fn.__floatscan.ir,
      Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  exact ⟨rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- The byte `setne 0x5b(%rsp)` stores (`pok != 0`). -/
def pokByte (v : Regs) : BitVec 8 :=
  if (!(testFlags (BitVec.setWidth 32 (Value.get 64 v[5]) &&& BitVec.setWidth 32 (Value.get 64 v[5]))).ZF.getD
      false) = true then 1 else 0

/-- Spill `pok != 0`; `(c|32) != 'n'`. -/
theorem stage205 (v : Regs) (m : KernelData) (w : Writable code m (word v 4 + 91) 1) (h : (word v 0).setWidth 32 = 48) :
    ∃ u, (block 205 Fn.__floatscan.b205 v m).blockStep image = .next (block 198 Fn.__floatscan.b198 u (memStore m (word v 4 + 91) (pokByte v))) ∧
      u[6] = v[6] ∧ u[12] = v[12] ∧ u[3] = v[3] ∧ u[4] = v[4] ∧ Fpu u v := by
  refine ⟨?_, ?step, ?_⟩
  case step =>
    rw [Thread.blockStep_enter lookup, Fn.__floatscan.b205_eval]
    dsimp only
    simp only [image_code]
    unfold word at w h
    erw [ite_eq_left w]
    rw [h, ite_eq_left (by decide)]
    simp only [Thread.transfer_jump_local, Thread.enter_of_func lookup, Fn.__floatscan.ir,
      Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  exact ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- The digit is '0'. -/
theorem stage198 (v : Regs) (m : KernelData) (h : (word v 6).setWidth 32 = 48) :
    ∃ u, (block 198 Fn.__floatscan.b198 v m).blockStep image = .next (block 199 Fn.__floatscan.b199 u m) ∧
      u[6] = v[6] ∧ u[12] = v[12] ∧ u[3] = v[3] ∧ u[4] = v[4] ∧ Fpu u v := by
  refine ⟨?_, ?step, ?_⟩
  case step =>
    rw [Thread.blockStep_enter lookup, Fn.__floatscan.b198_eval]
    unfold word at h
    rw [h, ite_eq_right (by decide)]
    simp only [Thread.transfer_jump_local, Thread.enter_of_func lookup, Fn.__floatscan.ir,
      Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  exact ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- The next `shgetc` reads in place. -/
theorem stage199 (v : Regs) (m : KernelData) (r1 : Readable m (word v 3 + 8) 8) (r2 : Readable m (word v 3 + 184) 8)
    (ne : memLoad m (word v 3 + 8) 64 ≠ memLoad m (word v 3 + 184) 64) :
    ∃ u, (block 199 Fn.__floatscan.b199 v m).blockStep image = .next (block 200 Fn.__floatscan.b200 u m) ∧
      word u 0 = memLoad m (word v 3 + 8) 64 ∧ u[6] = v[6] ∧ u[12] = v[12] ∧ u[3] = v[3] ∧ u[4] = v[4] ∧ Fpu u v := by
  refine ⟨?_, ?step, ?_⟩
  case step =>
    rw [Thread.blockStep_enter lookup, Fn.__floatscan.b199_eval]
    unfold word at r1 r2 ne
    rw [ite_eq_left r1, ite_eq_left r2, ite_eq_right (by rw [cmp_ne_zf_64 _ _ ne]; decide)]
    simp only [Thread.transfer_jump_local, Thread.enter_of_func lookup, Fn.__floatscan.ir,
      Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  exact ⟨rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- `*rpos++` gives the terminator. -/
theorem stage200 (v : Regs) (m : KernelData) (w : Writable code m (word v 3 + 8) 8) (r : Readable m (word v 0) 1) :
    ∃ u, (block 200 Fn.__floatscan.b200 v m).blockStep image = .next (block 201 Fn.__floatscan.b201 u (memStore m (word v 3 + 8) (word v 0 + 1))) ∧
      word u 0 = (memLoad (memStore m (word v 3 + 8) (word v 0 + 1)) (word v 0) 8).setWidth 64 ∧ u[6] = v[6] ∧ u[12] = v[12] ∧ u[3] = v[3] ∧ u[4] = v[4] ∧ Fpu u v := by
  refine ⟨?_, ?step, ?_⟩
  case step =>
    rw [Thread.blockStep_enter lookup, Fn.__floatscan.b200_eval]
    dsimp only
    simp only [image_code, readable_memStore_iff]
    unfold word at w r
    erw [ite_eq_left w, ite_eq_left r]
    simp only [Thread.transfer_jump_local, Thread.enter_of_func lookup, Fn.__floatscan.ir,
      Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  exact ⟨rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- Not `x`: no hexadecimal float. -/
theorem stage201 (v : Regs) (m : KernelData) (h : (word v 0).setWidth 32 = 0) :
    ∃ u, (block 201 Fn.__floatscan.b201 v m).blockStep image = .next (block 202 Fn.__floatscan.b202 u m) ∧
      u[6] = v[6] ∧ u[12] = v[12] ∧ u[3] = v[3] ∧ u[4] = v[4] ∧ Fpu u v := by
  refine ⟨?_, ?step, ?_⟩
  case step =>
    rw [Thread.blockStep_enter lookup, Fn.__floatscan.b201_eval]
    unfold word at h
    rw [h, ite_eq_right (by decide)]
    simp only [Thread.transfer_jump_local, Thread.enter_of_func lookup, Fn.__floatscan.ir,
      Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  exact ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- `shlim >= 0`. -/
theorem stage202 (v : Regs) (m : KernelData) (r : Readable m (word v 3 + 192) 8) (h : memLoad m (word v 3 + 192) 64 = 0) :
    ∃ u, (block 202 Fn.__floatscan.b202 v m).blockStep image = .next (block 203 Fn.__floatscan.b203 u m) ∧
      u[6] = v[6] ∧ u[12] = v[12] ∧ u[3] = v[3] ∧ u[4] = v[4] ∧ Fpu u v := by
  refine ⟨?_, ?step, ?_⟩
  case step =>
    rw [Thread.blockStep_enter lookup, Fn.__floatscan.b202_eval]
    unfold word at r h
    rw [ite_eq_left r, h, ite_eq_right (by decide)]
    simp only [Thread.transfer_jump_local, Thread.enter_of_func lookup, Fn.__floatscan.ir,
      Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  exact ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- `shunget`: `rpos--`. -/
theorem stage203 (v : Regs) (m : KernelData) (w : Writable code m (word v 3 + 8) 8) :
    ∃ u, (block 203 Fn.__floatscan.b203 v m).blockStep image = .next (block 204 Fn.__floatscan.b204 u (memStore m (word v 3 + 8) (memLoad m (word v 3 + 8) 64 - 1))) ∧
      u[6] = v[6] ∧ u[12] = v[12] ∧ u[3] = v[3] ∧ u[4] = v[4] ∧ Fpu u v := by
  refine ⟨?_, ?step, ?_⟩
  case step =>
    rw [Thread.blockStep_enter lookup, Fn.__floatscan.b203_eval]
    dsimp only
    simp only [image_code]
    unfold word at w
    erw [ite_eq_left w]
    simp only [Thread.transfer_jump_local, Thread.enter_of_func lookup, Fn.__floatscan.ir,
      Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  exact ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- The epilogue's six pops and the tail jump to decfloat. -/
theorem stage204 (v : Regs) (m : KernelData)
    (r : ∀ k ∈ ([104, 112, 120, 128, 136, 144] : List Nat), Readable m (word v 4 + BitVec.ofNat 64 k) 8) :
    ∃ u, (block 204 Fn.__floatscan.b204 v m).blockStep image = .ofOption (Thread.enterFn image "decfloat" u m []) ∧
      word u 4 = word v 4 + 152 ∧ word u 7 = word v 3 ∧ word u 8 = ((word v 12).setWidth 32).setWidth 64 ∧
      u[6] = v[6] ∧
      word u 3 = memLoad m (word v 4 + 104) 64 ∧ word u 5 = memLoad m (word v 4 + 112) 64 ∧
      word u 12 = memLoad m (word v 4 + 120) 64 ∧ word u 13 = memLoad m (word v 4 + 128) 64 ∧
      word u 14 = memLoad m (word v 4 + 136) 64 ∧ word u 15 = memLoad m (word v 4 + 144) 64 ∧ Fpu u v := by
  refine ⟨?_, ?step, ?_⟩
  case step =>
    rw [Thread.blockStep_enter lookup, Fn.__floatscan.b204_eval]
    unfold word at r
    erw [ite_eq_left (r 104 (by decide)), ite_eq_left (r 112 (by decide)), ite_eq_left (r 120 (by decide)),
      ite_eq_left (r 128 (by decide)), ite_eq_left (r 136 (by decide)), ite_eq_left (r 144 (by decide))]
    simp only [Thread.transfer_jump_fn]
    rfl
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

end ProvableZdr.Llama2c.Musl.Fmt.Floatscan
