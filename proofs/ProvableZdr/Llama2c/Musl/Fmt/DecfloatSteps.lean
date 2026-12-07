import ProvableZdr.Llama2c.Img.Evals364
import ProvableZdr.Llama2c.Img.Evals365
import ProvableZdr.Llama2c.Img.Evals367
import ProvableZdr.Llama2c.Img.Evals368
import ProvableZdr.Llama2c.Img.Evals372
import ProvableZdr.Llama2c.Musl.Fmt.X87Blocks
import ProvableZdr.Llama2c.Musl.Fmt.X87State
import ProvableZdr.Llama2c.Musl.Fmt.Region

/-! The blocks of decfloat executed for the input `"0"`: the prologue, the
leading-zero loop (one digit, then the terminator), the digit loop guard, the
exponent and unget tests, the zero test on `x[0]`, the `sign * 0.0` load and
the epilogue. Each lemma is one lifted block step on the full image. -/

namespace ProvableZdr.Llama2c.Musl.Fmt.Decfloat
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

set_option maxRecDepth 8192 in
theorem lookup : image.func "decfloat" = some (Fn.decfloat.ir place_decfloat) :=
  Image.ofList_func (code := code) namesNodup (e := ⟨Fn.decfloat.fn, place_decfloat⟩)
    (i := entries.findIdx (fun e => e.fn.name == "decfloat")) rfl

noncomputable abbrev block (b : Nat) (body : Placement → Body KernelData)
    (v : Regs) (m : KernelData) : Thread KernelData := ⟨"decfloat", b, 0, ⟨v, body place_decfloat, m⟩, []⟩

/-- The x87 and SSE state, and FS, that the path reads or must keep. -/
structure Fpu (u v : Regs) : Prop where
  mx : u[39] = v[39]
  f0 : u[40] = v[40]
  f1 : u[41] = v[41]
  f2 : u[42] = v[42]
  f3 : u[43] = v[43]
  f4 : u[44] = v[44]
  f5 : u[45] = v[45]
  f6 : u[46] = v[46]
  f7 : u[47] = v[47]
  sw : u[48] = v[48]
  tw : u[50] = v[50]
  cw : u[51] = v[51]
  fs : u[53] = v[53]

theorem Fpu.refl (v : Regs) : Fpu v v := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Fpu.trans {a b c : Regs} (h₁ : Fpu a b) (h₂ : Fpu b c) : Fpu a c :=
  ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2, h₁.3.trans h₂.3, h₁.4.trans h₂.4, h₁.5.trans h₂.5,
    h₁.6.trans h₂.6, h₁.7.trans h₂.7, h₁.8.trans h₂.8, h₁.9.trans h₂.9, h₁.10.trans h₂.10,
    h₁.11.trans h₂.11, h₁.12.trans h₂.12, h₁.13.trans h₂.13⟩

/-- Registers carried through the body: the frame base and the FILE. -/
structure Carry (b f : BitVec 64) (v0 u : Regs) : Prop where
  rsp : word u 4 = b
  file : word u 12 = f
  fpu : Fpu u v0

/-- The prologue's ten stores at the frame base `rsp - 0x2098`: six callee-saved
registers and decfloat's four spilled 32-bit arguments. -/
def entryStore (v : Regs) (m : KernelData) : KernelData :=
  let b := word v 4 - 8344
  let m := memStore m (b + BitVec.ofNat 64 8336) (word v 15)
  let m := memStore m (b + BitVec.ofNat 64 8328) (word v 14)
  let m := memStore m (b + BitVec.ofNat 64 8320) (word v 13)
  let m := memStore m (b + BitVec.ofNat 64 8312) (word v 12)
  let m := memStore m (b + BitVec.ofNat 64 8304) (word v 5)
  let m := memStore m (b + BitVec.ofNat 64 8296) (word v 3)
  let m := memStore m (b + BitVec.ofNat 64 88) ((word v 2).setWidth 32)
  let m := memStore m (b + BitVec.ofNat 64 32) ((word v 1).setWidth 32)
  let m := memStore m (b + BitVec.ofNat 64 84) ((word v 8).setWidth 32)
  memStore m (b + BitVec.ofNat 64 48) ((word v 9).setWidth 32)

theorem stage0 (v : Regs) (m : KernelData) (frame : Region m (word v 4 - 8344) 8352) :
    ∃ u, (block 0 Fn.decfloat.b0 v m).blockStep image = .next (block 3 Fn.decfloat.b3 u (entryStore v m)) ∧
      Carry (word v 4 - 8344) (word v 7) v u ∧ word u 0 = ((word v 6).setWidth 32).setWidth 64 ∧
      word u 13 = 0 := by
  have low := (frame.base_toNat (by decide)).1
  have w8 (k : Nat) (hk : 8 ≤ k ∧ k ≤ 48) : Writable code m (word v 4 - BitVec.ofNat 64 k) 8 := by
    rw [Region.sub_as_offset (j := 8344) (by omega) (by decide) low]
    exact frame.writeAt _ 8 (by omega) (by omega)
  have w4 (k : Nat) (hk : 8256 ≤ k ∧ k ≤ 8312) : Writable code m (word v 4 - BitVec.ofNat 64 k) 4 := by
    rw [Region.sub_as_offset (j := 8344) (by omega) (by decide) low]
    exact frame.writeAt _ 4 (by omega) (by omega)
  refine ⟨?_, ?step, ?_⟩
  case step =>
    rw [Thread.blockStep_enter lookup, Fn.decfloat.b0_eval]
    dsimp only
    simp only [image_code, writable_memStore_iff]
    erw [ite_eq_left (w8 8 (by omega)), ite_eq_left (w8 16 (by omega)), ite_eq_left (w8 24 (by omega)),
      ite_eq_left (w8 32 (by omega)), ite_eq_left (w8 40 (by omega)), ite_eq_left (w8 48 (by omega)),
      ite_eq_left (w4 8256 (by omega)), ite_eq_left (w4 8312 (by omega)), ite_eq_left (w4 8260 (by omega)),
      ite_eq_left (w4 8296 (by omega))]
    simp only [Thread.transfer_jump_local, Thread.enter_of_func lookup, Fn.decfloat.ir,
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
    have a7 : Value.get 64 v[4] - (8256 : BitVec 64) = (Value.get 64 v[4] - 8344) + BitVec.ofNat 64 88 :=
      Region.sub_as_offset (k := 8256) (j := 8344) (by decide) (by decide) low
    have a8 : Value.get 64 v[4] - (8312 : BitVec 64) = (Value.get 64 v[4] - 8344) + BitVec.ofNat 64 32 :=
      Region.sub_as_offset (k := 8312) (j := 8344) (by decide) (by decide) low
    have a9 : Value.get 64 v[4] - (8260 : BitVec 64) = (Value.get 64 v[4] - 8344) + BitVec.ofNat 64 84 :=
      Region.sub_as_offset (k := 8260) (j := 8344) (by decide) (by decide) low
    have a10 : Value.get 64 v[4] - (8296 : BitVec 64) = (Value.get 64 v[4] - 8344) + BitVec.ofNat 64 48 :=
      Region.sub_as_offset (k := 8296) (j := 8344) (by decide) (by decide) low
    rw [a1, a2, a3, a4, a5, a6, a7, a8, a9, a10]
    rfl
  exact ⟨⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩, rfl, rfl⟩


theorem Carry.next {b f : BitVec 64} {v0 v u : Regs} (h : Carry b f v0 v) (h4 : u[4] = v[4]) (h12 : u[12] = v[12])
    (hf : Fpu u v) : Carry b f v0 u :=
  ⟨by unfold word; rw [h4]; exact h.rsp, by unfold word; rw [h12]; exact h.file, hf.trans h.fpu⟩

theorem cmp_ne_zf_64 (a b : BitVec 64) (h : a ≠ b) : (cmpSpec a b).ZF = false := by
  rw [cmpSpec_ZF]; simpa using h

theorem stage3_digit (v : Regs) (m : KernelData) (h : (word v 0).setWidth 32 = 48) :
    ∃ u, (block 3 Fn.decfloat.b3 v m).blockStep image = .next (block 4 Fn.decfloat.b4 u m) ∧
      u[0] = v[0] ∧ u[4] = v[4] ∧ u[12] = v[12] ∧ u[13] = v[13] ∧ Fpu u v := by
  refine ⟨?_, ?step, ?_⟩
  case step =>
    rw [Thread.blockStep_enter lookup, Fn.decfloat.b3_eval]
    unfold word at h
    rw [h]
    rw [ite_eq_right (by decide)]
    simp only [Thread.transfer_jump_local, Thread.enter_of_func lookup, Fn.decfloat.ir,
      Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  exact ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

theorem stage3_end (v : Regs) (m : KernelData) (h : (word v 0).setWidth 32 = 0) :
    ∃ u, (block 3 Fn.decfloat.b3 v m).blockStep image = .next (block 6 Fn.decfloat.b6 u m) ∧
      u[0] = v[0] ∧ u[4] = v[4] ∧ u[12] = v[12] ∧ u[13] = v[13] ∧ Fpu u v := by
  refine ⟨?_, ?step, ?_⟩
  case step =>
    rw [Thread.blockStep_enter lookup, Fn.decfloat.b3_eval]
    unfold word at h
    rw [h]
    rw [ite_eq_left (by decide)]
    simp only [Thread.transfer_jump_local, Thread.enter_of_func lookup, Fn.decfloat.ir,
      Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  exact ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- The inline `shgetc`: `rpos` differs from `shend`, so the byte is read
in place. -/
theorem stage4 (v : Regs) (m : KernelData) (r1 : Readable m (word v 12 + 8) 8)
    (r2 : Readable m (word v 12 + 184) 8)
    (ne : memLoad m (word v 12 + 8) 64 ≠ memLoad m (word v 12 + 184) 64) :
    ∃ u, (block 4 Fn.decfloat.b4 v m).blockStep image = .next (block 5 Fn.decfloat.b5 u m) ∧
      word u 0 = memLoad m (word v 12 + 8) 64 ∧ u[4] = v[4] ∧ u[12] = v[12] ∧ u[13] = v[13] ∧ Fpu u v := by
  refine ⟨?_, ?step, ?_⟩
  case step =>
    rw [Thread.blockStep_enter lookup, Fn.decfloat.b4_eval]
    unfold word at r1 r2 ne
    rw [ite_eq_left r1, ite_eq_left r2, ite_eq_right (by rw [cmp_ne_zf_64 _ _ ne]; decide)]
    simp only [Thread.transfer_jump_local, Thread.enter_of_func lookup, Fn.decfloat.ir,
      Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  exact ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- `*rpos++`: store the advanced position and read the byte. -/
theorem stage5 (v : Regs) (m : KernelData) (w : Writable code m (word v 12 + 8) 8) (r : Readable m (word v 0) 1) :
    ∃ u, (block 5 Fn.decfloat.b5 v m).blockStep image = .next (block 2 Fn.decfloat.b2 u (memStore m (word v 12 + 8) (word v 0 + 1))) ∧
      word u 0 = (memLoad (memStore m (word v 12 + 8) (word v 0 + 1)) (word v 0) 8).setWidth 64 ∧
      u[4] = v[4] ∧ u[12] = v[12] ∧ u[13] = v[13] ∧ Fpu u v := by
  refine ⟨?_, ?step, ?_⟩
  case step =>
    rw [Thread.blockStep_enter lookup, Fn.decfloat.b5_eval]
    dsimp only
    simp only [image_code, readable_memStore_iff]
    unfold word at w r
    erw [ite_eq_left w, ite_eq_left r]
    simp only [Thread.transfer_jump_local, Thread.enter_of_func lookup, Fn.decfloat.ir,
      Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  exact ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- `gotdig = 1` in the leading-zero loop. -/
theorem stage2 (v : Regs) (m : KernelData) :
    ∃ u, (block 2 Fn.decfloat.b2 v m).blockStep image = .next (block 3 Fn.decfloat.b3 u m) ∧
      u[0] = v[0] ∧ u[4] = v[4] ∧ u[12] = v[12] ∧ word u 13 = 1 ∧ Fpu u v := by
  refine ⟨?_, ?step, ?_⟩
  case step =>
    rw [Thread.blockStep_enter lookup, Fn.decfloat.b2_eval]

    simp only [Thread.transfer_jump_local, Thread.enter_of_func lookup, Fn.decfloat.ir,
      Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  exact ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- Not a radix point. -/
theorem stage6 (v : Regs) (m : KernelData) (h : (word v 0).setWidth 32 = 0) :
    ∃ u, (block 6 Fn.decfloat.b6 v m).blockStep image = .next (block 7 Fn.decfloat.b7 u m) ∧
      u[0] = v[0] ∧ u[4] = v[4] ∧ u[12] = v[12] ∧ u[13] = v[13] ∧ Fpu u v := by
  refine ⟨?_, ?step, ?_⟩
  case step =>
    rw [Thread.blockStep_enter lookup, Fn.decfloat.b6_eval]
    unfold word at h
    rw [h]
    rw [ite_eq_right (by decide)]
    simp only [Thread.transfer_jump_local, Thread.enter_of_func lookup, Fn.decfloat.ir,
      Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  exact ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- `x[0] = 0`, then the digit loop. -/
theorem stage7 (v : Regs) (m : KernelData) (w : Writable code m (word v 4 + 96) 4) :
    ∃ u, (block 7 Fn.decfloat.b7 v m).blockStep image = .next (block 29 Fn.decfloat.b29 u (memStore m (word v 4 + 96) (0 : BitVec 32))) ∧
      u[0] = v[0] ∧ u[4] = v[4] ∧ u[12] = v[12] ∧ u[13] = v[13] ∧ Fpu u v := by
  refine ⟨?_, ?step, ?_⟩
  case step =>
    rw [Thread.blockStep_enter lookup, Fn.decfloat.b7_eval]
    dsimp only
    simp only [image_code]
    unfold word at w
    erw [ite_eq_left w]
    simp only [Thread.transfer_jump_local, Thread.enter_of_func lookup, Fn.decfloat.ir,
      Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  exact ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- The terminator is not a digit. -/
theorem stage29 (v : Regs) (m : KernelData) (h : (word v 0).setWidth 32 = 0) :
    ∃ u, (block 29 Fn.decfloat.b29 v m).blockStep image = .next (block 30 Fn.decfloat.b30 u m) ∧
      u[0] = v[0] ∧ u[4] = v[4] ∧ u[12] = v[12] ∧ u[13] = v[13] ∧ Fpu u v := by
  refine ⟨?_, ?step, ?_⟩
  case step =>
    rw [Thread.blockStep_enter lookup, Fn.decfloat.b29_eval]
    have e : (Value.get 64 v[0] - 48).setWidth 32 = (Value.get 64 v[0]).setWidth 32 - 48 := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, BitVec.toNat_sub]; omega
    unfold word at h
    rw [e, h]
    rw [ite_eq_right (by decide)]
    simp only [Thread.transfer_jump_local, Thread.enter_of_func lookup, Fn.decfloat.ir,
      Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  exact ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- Nor a radix point. -/
theorem stage30 (v : Regs) (m : KernelData) (h : (word v 0).setWidth 32 = 0) :
    ∃ u, (block 30 Fn.decfloat.b30 v m).blockStep image = .next (block 35 Fn.decfloat.b35 u m) ∧
      u[0] = v[0] ∧ u[4] = v[4] ∧ u[12] = v[12] ∧ u[13] = v[13] ∧ Fpu u v := by
  refine ⟨?_, ?step, ?_⟩
  case step =>
    rw [Thread.blockStep_enter lookup, Fn.decfloat.b30_eval]
    unfold word at h
    rw [h]
    rw [ite_eq_left (by decide)]
    simp only [Thread.transfer_jump_local, Thread.enter_of_func lookup, Fn.decfloat.ir,
      Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  exact ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- A digit was seen (`gotdig`). -/
theorem stage35 (v : Regs) (m : KernelData) (h : (word v 13).setWidth 32 = 1) :
    ∃ u, (block 35 Fn.decfloat.b35 v m).blockStep image = .next (block 36 Fn.decfloat.b36 u m) ∧
      u[0] = v[0] ∧ u[4] = v[4] ∧ u[12] = v[12] ∧ Fpu u v := by
  refine ⟨?_, ?step, ?_⟩
  case step =>
    rw [Thread.blockStep_enter lookup, Fn.decfloat.b35_eval]
    unfold word at h
    rw [h]
    rw [ite_eq_right (by decide)]
    simp only [Thread.transfer_jump_local, Thread.enter_of_func lookup, Fn.decfloat.ir,
      Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  exact ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- No exponent. -/
theorem stage36 (v : Regs) (m : KernelData) (h : (word v 0).setWidth 32 = 0) :
    ∃ u, (block 36 Fn.decfloat.b36 v m).blockStep image = .next (block 37 Fn.decfloat.b37 u m) ∧
      u[0] = v[0] ∧ u[4] = v[4] ∧ u[12] = v[12] ∧ Fpu u v := by
  refine ⟨?_, ?step, ?_⟩
  case step =>
    rw [Thread.blockStep_enter lookup, Fn.decfloat.b36_eval]
    unfold word at h
    rw [h]
    rw [ite_eq_right (by decide)]
    simp only [Thread.transfer_jump_local, Thread.enter_of_func lookup, Fn.decfloat.ir,
      Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  exact ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- The terminator is not EOF. -/
theorem stage37 (v : Regs) (m : KernelData) (h : (word v 0).setWidth 32 = 0) :
    ∃ u, (block 37 Fn.decfloat.b37 v m).blockStep image = .next (block 38 Fn.decfloat.b38 u m) ∧
      u[4] = v[4] ∧ u[12] = v[12] ∧ Fpu u v := by
  refine ⟨?_, ?step, ?_⟩
  case step =>
    rw [Thread.blockStep_enter lookup, Fn.decfloat.b37_eval]
    unfold word at h
    rw [h]
    rw [ite_eq_right (by decide)]
    simp only [Thread.transfer_jump_local, Thread.enter_of_func lookup, Fn.decfloat.ir,
      Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  exact ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- `shlim >= 0`, so `shunget` steps back. -/
theorem stage38 (v : Regs) (m : KernelData) (r : Readable m (word v 12 + 192) 8) (h : memLoad m (word v 12 + 192) 64 = 0) :
    ∃ u, (block 38 Fn.decfloat.b38 v m).blockStep image = .next (block 39 Fn.decfloat.b39 u m) ∧
      u[4] = v[4] ∧ u[12] = v[12] ∧ Fpu u v := by
  refine ⟨?_, ?step, ?_⟩
  case step =>
    rw [Thread.blockStep_enter lookup, Fn.decfloat.b38_eval]
    unfold word at r h
    rw [ite_eq_left r, h]
    rw [ite_eq_right (by decide)]
    simp only [Thread.transfer_jump_local, Thread.enter_of_func lookup, Fn.decfloat.ir,
      Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  exact ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- `rpos--`. -/
theorem stage39 (v : Regs) (m : KernelData) (w : Writable code m (word v 12 + 8) 8) :
    ∃ u, (block 39 Fn.decfloat.b39 v m).blockStep image = .next (block 40 Fn.decfloat.b40 u (memStore m (word v 12 + 8) (memLoad m (word v 12 + 8) 64 - 1))) ∧
      u[4] = v[4] ∧ u[12] = v[12] ∧ Fpu u v := by
  refine ⟨?_, ?step, ?_⟩
  case step =>
    rw [Thread.blockStep_enter lookup, Fn.decfloat.b39_eval]
    dsimp only
    simp only [image_code]
    unfold word at w
    erw [ite_eq_left w]
    simp only [Thread.transfer_jump_local, Thread.enter_of_func lookup, Fn.decfloat.ir,
      Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  exact ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- `x[0] == 0`: the zero shortcut. -/
theorem stage40 (v : Regs) (m : KernelData) (r : Readable m (word v 4 + 96) 4) (h : memLoad m (word v 4 + 96) 32 = 0) :
    ∃ u, (block 40 Fn.decfloat.b40 v m).blockStep image = .next (block 74 Fn.decfloat.b74 u m) ∧
      u[4] = v[4] ∧ u[12] = v[12] ∧ Fpu u v := by
  refine ⟨?_, ?step, ?_⟩
  case step =>
    rw [Thread.blockStep_enter lookup, Fn.decfloat.b40_eval]
    unfold word at r h
    rw [ite_eq_left r, h]
    rw [ite_eq_left (by decide)]
    simp only [Thread.transfer_jump_local, Thread.enter_of_func lookup, Fn.decfloat.ir,
      Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  exact ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- The x87 result of `fldl` for an exact positive zero: TOP decreases, the
new top register holds extended zero and its tag is "zero". -/
structure LoadedZero (v u : Regs) : Prop where
  fpr : ∀ r : BitVec 3, fprArg u r = if r = fswTop (v[48].get 16) - 1 then 0 else fprArg v r
  fsw : u[48].get 16 = fswRest (fswSetTop (fswRest (v[48].get 16)) (fswTop (v[48].get 16) - 1))
  ftw : u[50].get 16 = ftwSet (v[50].get 16) (fswTop (v[48].get 16) - 1) 1
  fcw : u[51] = v[51]
  mx : u[39].get 32 = v[39].get 32
  fs : u[53] = v[53]

/-- `(double)sign * 0.0` for the positive sign, its binary64 spill and `fldl`. -/
theorem stage74 (v : Regs) (m : KernelData) (mx : MxDefault (v[39].get 32))
    (rs : Readable m (word v 4 + 84) 4) (sign : memLoad m (word v 4 + 84) 32 = 1)
    (w : Writable code m (word v 4) 8) (r : Readable m (word v 4) 8)
    (fcw : FcwMasked (v[51].get 16)) (es : fswES (v[48].get 16) = 0)
    (empty : ftwTag (v[50].get 16) (fswTop (v[48].get 16) + 7) = 3) :
    ∃ u, (block 74 Fn.decfloat.b74 v m).blockStep image =
        .next (block 75 Fn.decfloat.b75 u (memStore m (word v 4) (0 : BitVec 64))) ∧
      u[4] = v[4] ∧ u[12] = v[12] ∧ LoadedZero v u := by
  obtain ⟨mask, p2, p3, p4⟩ := zero_product mx
  have ok := (entries_ok_false (place_decfloat.pc Fn.decfloat.code 247) v
    (memStore m (word v 4) (0 : BitVec 64))).mpr ⟨fcw, es, empty⟩
  have back : memLoad (memStore m (word v 4) (0 : BitVec 64)) (word v 4) 64 = 0 :=
    memLoad_memStore_kernel code m _ (by decide) (by decide) _ w
  refine ⟨?_, ?step, ?_⟩
  case step =>
    rw [Thread.blockStep_enter lookup, Fn.decfloat.b74_eval]
    dsimp only
    unfold word at rs sign w r back
    rw [sign, p4, p3, p2, mxOr_zero, mxOr_zero]
    simp only [image_code]
    erw [ite_eq_left (And.intro mask rs), ite_eq_left mask, ite_eq_left w]
    have addr := entries_addr_none (place_decfloat.pc Fn.decfloat.code 247) v (memStore m (word v 4) (0 : BitVec 64))
      (place_decfloat.pc Fn.decfloat.code 247 + 3)
    simp only [x87Entries] at ok addr
    unfold word at ok addr
    have r' : Readable (memStore m (Value.get 64 v[4]) (0 : BitVec 64)) (Value.get 64 v[4]) 8 := by
      rw [readable_memStore_iff]; exact r
    simp only [ok, addr, r', and_self, ↓reduceIte]
    rw [back, fld_zero, x87Tag_zero, fswOrFlags_zero]
    simp only [Thread.transfer_jump_local, Thread.enter_of_func lookup, Fn.decfloat.ir,
      Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  refine ⟨rfl, rfl, ⟨?_, ?_, ?_, rfl, ?_, rfl⟩⟩
  · intro q
    have cases : ∀ r : BitVec 3, r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by decide
    rcases cases q with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      dsimp only [fprArg, BitVec.reduceToNat, Nat.reduceAdd, X86Proofs.CFG.reduceGetElem] <;>
      simp only [Value.get, BitVec.setWidth_eq, fswTop_fswRest] <;>
      exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)
  · dsimp only [X86Proofs.CFG.reduceGetElem]; simp only [Value.get, BitVec.setWidth_eq, fswTop_fswRest]
  · dsimp only [X86Proofs.CFG.reduceGetElem]; simp only [Value.get, BitVec.setWidth_eq, fswTop_fswRest]
  · dsimp only [X86Proofs.CFG.reduceGetElem]; simp only [Value.get, BitVec.setWidth_eq]

set_option maxRecDepth 16384 in
/-- The epilogue: six pops and `ret`. -/
theorem stage75 (v : Regs) (m : KernelData)
    (r : ∀ k ∈ ([8296, 8304, 8312, 8320, 8328, 8336, 8344] : List Nat),
      Readable m (word v 4 + BitVec.ofNat 64 k) 8)
    (low : (memLoad m (word v 4 + 8344) 64).toNat < Memory.userLimit) :
    ∃ o, (block 75 Fn.decfloat.b75 v m).blockStep image = .done o ∧
      o.tag = some ⟨64, memLoad m (word v 4 + 8344) 64⟩ ∧ o.store = m ∧
      word o.values 4 = word v 4 + 8352 ∧
      word o.values 3 = memLoad m (word v 4 + 8296) 64 ∧ word o.values 5 = memLoad m (word v 4 + 8304) 64 ∧
      word o.values 12 = memLoad m (word v 4 + 8312) 64 ∧ word o.values 13 = memLoad m (word v 4 + 8320) 64 ∧
      word o.values 14 = memLoad m (word v 4 + 8328) 64 ∧ word o.values 15 = memLoad m (word v 4 + 8336) 64 ∧
      Fpu o.values v := by
  refine ⟨?_, ?step, ?_⟩
  case step =>
    rw [Thread.blockStep_enter lookup, Fn.decfloat.b75_eval]
    unfold word at r low
    erw [ite_eq_left (r 8296 (by decide)), ite_eq_left (r 8304 (by decide)), ite_eq_left (r 8312 (by decide)),
      ite_eq_left (r 8320 (by decide)), ite_eq_left (r 8328 (by decide)), ite_eq_left (r 8336 (by decide)),
      ite_eq_left (And.intro (r 8344 (by decide)) low)]
    simp only [Thread.transfer_returned, Thread.ret_nil]
    rfl
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

end ProvableZdr.Llama2c.Musl.Fmt.Decfloat
