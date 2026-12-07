import ProvableZdr.Mallocng.AllocMeta.Addr
import ProvableZdr.Mallocng.Common
import ProvableZdr.Llama2c.Img.Evals166
import ProvableZdr.Llama2c.Img.Evals167
import ProvableZdr.Llama2c.Img.Evals168
import ProvableZdr.Llama2c.Img.Evals169
import ProvableZdr.Llama2c.Img.Evals170
import ProvableZdr.Llama2c.Img.Evals171
import ProvableZdr.Llama2c.Img.Evals172
import X86Proofs.Refine.Lemma.Norm

/-!
# `__malloc_alloc_meta`: block lemmas

One lemma per block of `alloc_meta` (`0x4069e0`, 181 instructions, 47 blocks): the successor, the
store and the registers the paths read. Block map (lifted index → address, objdump):

- `b0` `4069e0` pushes, frame, `init_done` test → `b6` (0) / `b1`;
- `b1` `4069f2` `free_meta_head` → `b13` (0) / `b2`; `b2`–`b4`, `b45`, `b46`: the dequeue;
- `b5` `406a30` epilogue, returns RBX;
- `b6`–`b12`: `get_random_secret` (the auxv scan, `memcpy`) and `init_done = 1` → `b1`;
- `b13` `406aad` `avail_meta_count` → `b16` (0) / `b14`; `b14`, `b15`: issue the next slot → `b5`;
- `b16`–`b44`: a new meta area (reserve + `__mprotect`, `brk`, `__mmap`).
-/

namespace ProvableZdr.Mallocng.AM

set_option maxRecDepth 8192

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (word Regs)

set_option maxRecDepth 8192 in
theorem func_am : image.func "__malloc_alloc_meta" =
    some (Fn.__malloc_alloc_meta.ir place___malloc_alloc_meta) :=
  Image.ofList_func (code := code) namesNodup (e := ⟨Fn.__malloc_alloc_meta.fn, place___malloc_alloc_meta⟩)
    (i := entries.findIdx (fun e => e.fn.name == "__malloc_alloc_meta")) rfl

set_option maxRecDepth 8192 in
theorem entry_am : image.entry "__malloc_alloc_meta" =
    some ⟨Fn.__malloc_alloc_meta.fn, place___malloc_alloc_meta⟩ :=
  Image.ofList_entry (code := code) namesNodup (e := ⟨Fn.__malloc_alloc_meta.fn, place___malloc_alloc_meta⟩)
    (i := entries.findIdx (fun e => e.fn.name == "__malloc_alloc_meta")) rfl

noncomputable abbrev blk (b : Nat) (body : Placement → Body KernelData) (v : Regs)
    (m : KernelData) (s : List (Frame KernelData)) : Thread KernelData :=
  ⟨"__malloc_alloc_meta", b, 0, ⟨v, body place___malloc_alloc_meta, m⟩, s⟩

/-- The jump to a local block, after the evaluation. -/
macro "am_jump" : tactic => `(tactic| (simp only [Thread.transfer_jump_local, Thread.enter_of_func func_am,
    Fn.__malloc_alloc_meta.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]; rfl))

/-- The registers a block leaves. -/
macro "am_regs" : tactic => `(tactic| (intro i hi; intros; replace hi : i < 55 := hi; iterate 55 (cases ‹Nat› <;> first | rfl | (exfalso; omega) | skip)))

/-- The three pushes of the prologue (R12, RBP, RBX). -/
noncomputable abbrev push3 (m : KernelData) (v : Regs) : KernelData :=
  memStore (memStore (memStore m (word v 4 - 8) (word v 12)) (word v 4 - 16) (word v 5))
    (word v 4 - 24) (word v 3)

/-- Block 0: the prologue and the `init_done` test. -/
theorem b0_step (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (w8 : Writable image.code m (word v 4 - 8) 8) (w16 : Writable image.code m (word v 4 - 16) 8)
    (w24 : Writable image.code m (word v 4 - 24) 8) (r : Readable m (ctxAddr + 8) 4) :
    ∃ v', (blk 0 Fn.__malloc_alloc_meta.b0 v m s).blockStep image =
        .next (if memLoad (push3 m v) (ctxAddr + 8) 32 = 0 then
            blk 6 Fn.__malloc_alloc_meta.b6 v' (push3 m v) s
          else blk 1 Fn.__malloc_alloc_meta.b1 v' (push3 m v) s) ∧
      word v' 4 = word v 4 - 40 ∧
      (∀ i (hi : i < Reg.count), i ≠ 0 → i ≠ 4 → i ≠ 19 → v'[i] = v[i]) := by
  have w8' : Writable image.code m (Value.get 64 v[4] - 8) 8 := w8
  have w16' : Writable image.code (memStore m (Value.get 64 v[4] - 8) (Value.get 64 v[12]))
      (Value.get 64 v[4] - 16) 8 := w16.memStore _ _
  have w24' : Writable image.code (memStore (memStore m (Value.get 64 v[4] - 8) (Value.get 64 v[12]))
      (Value.get 64 v[4] - 16) (Value.get 64 v[5])) (Value.get 64 v[4] - 24) 8 :=
    (w24.memStore _ _).memStore _ _
  have r' : Readable (push3 m v) (ctxAddr + BitVec.ofNat 64 8) 4 :=
    ((r.memStore _ _).memStore _ _).memStore _ _
  rw [Thread.blockStep_enter func_am, Fn.__malloc_alloc_meta.b0_eval]
  simp only [rip0, w8', w16', w24', ↓reduceIte, X86Proofs.Refine.testFlags_ZF, BitVec.and_self]
  simp only [push3, word] at r'
  simp only [r', ↓reduceIte]
  by_cases h : memLoad (push3 m v) (ctxAddr + 8) 32 = 0
  · have h' : memLoad (memStore (memStore (memStore m (Value.get 64 v[4] - 8) (Value.get 64 v[12]))
        (Value.get 64 v[4] - 16) (Value.get 64 v[5])) (Value.get 64 v[4] - 24) (Value.get 64 v[3]))
        (ctxAddr + BitVec.ofNat 64 8) 32 = 0 := h
    simp only [h, h', beq_self_eq_true, ↓reduceIte]
    refine ⟨?_, ?step, ?rsp, ?_⟩
    case step =>
      simp only [Thread.transfer_jump_local, Thread.enter_of_func func_am,
        Fn.__malloc_alloc_meta.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
      rfl
    case rsp => rfl
    intro i hi n0 n4 n19
    change i < 55 at hi
    iterate 55 (cases ‹Nat› <;> first | rfl | (exfalso; omega) | skip)
  · have h' : ¬memLoad (memStore (memStore (memStore m (Value.get 64 v[4] - 8) (Value.get 64 v[12]))
        (Value.get 64 v[4] - 16) (Value.get 64 v[5])) (Value.get 64 v[4] - 24) (Value.get 64 v[3]))
        (ctxAddr + BitVec.ofNat 64 8) 32 = 0 := h
    have hb : (memLoad (memStore (memStore (memStore m (Value.get 64 v[4] - 8) (Value.get 64 v[12]))
        (Value.get 64 v[4] - 16) (Value.get 64 v[5])) (Value.get 64 v[4] - 24) (Value.get 64 v[3]))
        (ctxAddr + BitVec.ofNat 64 8) 32 == 0) = false := by simpa using h'
    simp only [h, hb, Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, ?step, ?rsp, ?_⟩
    case step =>
      simp only [Thread.transfer_jump_local, Thread.enter_of_func func_am,
        Fn.__malloc_alloc_meta.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
      rfl
    case rsp => rfl
    intro i hi n0 n4 n19
    change i < 55 at hi
    iterate 55 (cases ‹Nat› <;> first | rfl | (exfalso; omega) | skip)


/-- Block 1: `free_meta_head`. -/
theorem b1_step (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (r : Readable m (ctxAddr + BitVec.ofNat 64 16) 8) :
    ∃ v', (blk 1 Fn.__malloc_alloc_meta.b1 v m s).blockStep image =
        .next (if memLoad m (ctxAddr + BitVec.ofNat 64 16) 64 = 0 then
            blk 13 Fn.__malloc_alloc_meta.b13 v' m s
          else blk 2 Fn.__malloc_alloc_meta.b2 v' m s) ∧
      word v' 3 = memLoad m (ctxAddr + BitVec.ofNat 64 16) 64 ∧
      (∀ i (hi : i < Reg.count), i ≠ 3 → i ≠ 19 → v'[i] = v[i]) := by
  rw [Thread.blockStep_enter func_am, Fn.__malloc_alloc_meta.b1_eval]
  simp only [rip1, r, ↓reduceIte, X86Proofs.Refine.testFlags_ZF, BitVec.and_self]
  by_cases h : memLoad m (ctxAddr + BitVec.ofNat 64 16) 64 = 0
  · simp only [h, beq_self_eq_true, ↓reduceIte]
    refine ⟨?_, ?step, ?a, ?k⟩
    case step => am_jump
    case a => rfl
    case k => am_regs
  · have hb : (memLoad m (ctxAddr + BitVec.ofNat 64 16) 64 == 0) = false := by simpa using h
    simp only [h, hb, Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, ?step, ?a, ?k⟩
    case step => am_jump
    case a => rfl
    case k => am_regs

/-- Block 2: the head's `next`, the one-element test. -/
theorem b2_step (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (r : Readable m (word v 3 + 8) 8) :
    ∃ v', (blk 2 Fn.__malloc_alloc_meta.b2 v m s).blockStep image =
        .next (if word v 3 = memLoad m (word v 3 + 8) 64 then
            blk 46 Fn.__malloc_alloc_meta.b46 v' m s
          else blk 3 Fn.__malloc_alloc_meta.b3 v' m s) ∧
      word v' 0 = memLoad m (word v 3 + 8) 64 ∧
      (∀ i (hi : i < Reg.count), i ≠ 0 → i ≠ 19 → v'[i] = v[i]) := by
  have r' : Readable m (Value.get 64 v[3] + 8) 8 := r
  rw [Thread.blockStep_enter func_am, Fn.__malloc_alloc_meta.b2_eval]
  simp only [r', ↓reduceIte, X86Proofs.cmpSpec_ZF]
  by_cases h : word v 3 = memLoad m (word v 3 + 8) 64
  · have hb : (Value.get 64 v[3] == memLoad m (Value.get 64 v[3] + 8) 64) = true := beq_iff_eq.mpr h
    simp only [eq_true h, ↓reduceIte]
    simp only [hb, ↓reduceIte]
    refine ⟨?_, ?step, ?a, ?k⟩
    case step => am_jump
    case a => rfl
    case k => am_regs
  · have h' : ¬Value.get 64 v[3] = memLoad m (Value.get 64 v[3] + 8) 64 := h
    have hb : (Value.get 64 v[3] == memLoad m (Value.get 64 v[3] + 8) 64) = false := beq_eq_false_iff_ne.mpr h'
    simp only [eq_false h, ↓reduceIte]
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, ?step, ?a, ?k⟩
    case step => am_jump
    case a => rfl
    case k => am_regs

/-- The dequeue's first store, `m->prev->next = m->next`. -/
noncomputable abbrev deq1 (m : KernelData) (v : Regs) : KernelData :=
  memStore m (memLoad m (word v 3) 64 + 8) (word v 0)

/-- The dequeue's second store, `m->next->prev = m->prev`. -/
noncomputable abbrev deq2 (m : KernelData) (v : Regs) : KernelData :=
  memStore (deq1 m v) (word v 0) (memLoad (deq1 m v) (word v 3) 64)

/-- Block 3: unlink the head of a ring of two or more, the head test. -/
theorem b3_step (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (r0 : Readable m (word v 3) 8) (w1 : Writable image.code m (memLoad m (word v 3) 64 + 8) 8)
    (w2 : Writable image.code m (word v 0) 8) (rc : Readable m (ctxAddr + BitVec.ofNat 64 16) 8) :
    ∃ v', (blk 3 Fn.__malloc_alloc_meta.b3 v m s).blockStep image =
        .next (if word v 3 = memLoad (deq2 m v) (ctxAddr + BitVec.ofNat 64 16) 64 then
            blk 45 Fn.__malloc_alloc_meta.b45 v' (deq2 m v) s
          else blk 4 Fn.__malloc_alloc_meta.b4 v' (deq2 m v) s) ∧
      word v' 2 = memLoad (deq1 m v) (word v 3) 64 ∧
      (∀ i (hi : i < Reg.count), i ≠ 2 → i ≠ 19 → v'[i] = v[i]) := by
  have r0' : Readable m (Value.get 64 v[3]) 8 := r0
  have w1' : Writable image.code m (memLoad m (Value.get 64 v[3]) 64 + 8) 8 := w1
  have r1' : Readable (memStore m (memLoad m (Value.get 64 v[3]) 64 + 8) (Value.get 64 v[0]))
      (Value.get 64 v[3]) 8 := r0.memStore _ _
  have w2' : Writable image.code (memStore m (memLoad m (Value.get 64 v[3]) 64 + 8) (Value.get 64 v[0]))
      (Value.get 64 v[0]) 8 := w2.memStore _ _
  have rc' : Readable (deq2 m v) (ctxAddr + BitVec.ofNat 64 16) 8 := (rc.memStore _ _).memStore _ _
  rw [Thread.blockStep_enter func_am, Fn.__malloc_alloc_meta.b3_eval]
  simp only [rip2, r0', w1', r1', w2', ↓reduceIte, X86Proofs.cmpSpec_ZF]
  simp only [deq2, deq1, word] at rc'
  simp only [rc', ↓reduceIte]
  by_cases h : word v 3 = memLoad (deq2 m v) (ctxAddr + BitVec.ofNat 64 16) 64
  · have h' : Value.get 64 v[3] = memLoad (memStore (memStore m (memLoad m (Value.get 64 v[3]) 64 + 8)
        (Value.get 64 v[0])) (Value.get 64 v[0]) (memLoad (memStore m (memLoad m (Value.get 64 v[3]) 64 + 8)
        (Value.get 64 v[0])) (Value.get 64 v[3]) 64)) (ctxAddr + BitVec.ofNat 64 16) 64 := h
    have hb : (Value.get 64 v[3] == memLoad (memStore (memStore m (memLoad m (Value.get 64 v[3]) 64 + 8)
        (Value.get 64 v[0])) (Value.get 64 v[0]) (memLoad (memStore m (memLoad m (Value.get 64 v[3]) 64 + 8)
        (Value.get 64 v[0])) (Value.get 64 v[3]) 64)) (ctxAddr + BitVec.ofNat 64 16) 64) = true := beq_iff_eq.mpr h'
    simp only [eq_true h, ↓reduceIte]
    simp only [hb, ↓reduceIte]
    refine ⟨?_, ?step, ?a, ?k⟩
    case step => am_jump
    case a => rfl
    case k => am_regs
  · have h' : ¬Value.get 64 v[3] = memLoad (memStore (memStore m (memLoad m (Value.get 64 v[3]) 64 + 8)
        (Value.get 64 v[0])) (Value.get 64 v[0]) (memLoad (memStore m (memLoad m (Value.get 64 v[3]) 64 + 8)
        (Value.get 64 v[0])) (Value.get 64 v[3]) 64)) (ctxAddr + BitVec.ofNat 64 16) 64 := h
    have hb : (Value.get 64 v[3] == memLoad (memStore (memStore m (memLoad m (Value.get 64 v[3]) 64 + 8)
        (Value.get 64 v[0])) (Value.get 64 v[0]) (memLoad (memStore m (memLoad m (Value.get 64 v[3]) 64 + 8)
        (Value.get 64 v[0])) (Value.get 64 v[3]) 64)) (ctxAddr + BitVec.ofNat 64 16) 64) = false :=
      beq_eq_false_iff_ne.mpr h'
    simp only [eq_false h, ↓reduceIte]
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, ?step, ?a, ?k⟩
    case step => am_jump
    case a => rfl
    case k => am_regs

/-- Block 4: clear `prev` and `next` of the dequeued meta. -/
theorem b4_step (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (w : Writable image.code m (word v 3) 16) :
    ∃ v', (blk 4 Fn.__malloc_alloc_meta.b4 v m s).blockStep image =
        .next (blk 5 Fn.__malloc_alloc_meta.b5 v' (memStore m (word v 3) (0 : BitVec 128)) s) ∧
      (∀ i (hi : i < Reg.count), i ≠ 23 → v'[i] = v[i]) := by
  have w' : Writable image.code m (Value.get 64 v[3]) 16 := w
  rw [Thread.blockStep_enter func_am, Fn.__malloc_alloc_meta.b4_eval]
  simp only [w', ↓reduceIte]
  refine ⟨?_, ?step, ?k⟩
  case step => am_jump
  case k => am_regs

/-- Block 5: the epilogue; returns RBX. -/
theorem b5_done (v : Regs) (m : KernelData)
    (r16 : Readable m (word v 4 + 16) 8) (r24 : Readable m (word v 4 + 24) 8)
    (r32 : Readable m (word v 4 + 32) 8) (r40 : Readable m (word v 4 + 40) 8)
    (lo : (memLoad m (word v 4 + 40) 64).toNat < Memory.userLimit) :
    ∃ o : CFG.Output Value KernelData Reg.count,
      (blk 5 Fn.__malloc_alloc_meta.b5 v m []).blockStep image = .done o ∧
      o.store = m ∧ o.tag = some ⟨64, memLoad m (word v 4 + 40) 64⟩ ∧
      word o.values 0 = word v 3 ∧ word o.values 3 = memLoad m (word v 4 + 16) 64 ∧
      word o.values 4 = word v 4 + 48 ∧ word o.values 5 = memLoad m (word v 4 + 24) 64 ∧
      word o.values 12 = memLoad m (word v 4 + 32) 64 ∧
      (∀ i (hi : i < Reg.count), i ≠ 0 → i ≠ 3 → i ≠ 4 → i ≠ 5 → i ≠ 12 → o.values[i] = v[i]) := by
  have r16' : Readable m (Value.get 64 v[4] + 16) 8 := r16
  have r24' : Readable m (Value.get 64 v[4] + 24) 8 := r24
  have r32' : Readable m (Value.get 64 v[4] + 32) 8 := r32
  have r40' : Readable m (Value.get 64 v[4] + 40) 8 := r40
  have lo' : (memLoad m (Value.get 64 v[4] + 40) 64).toNat < Memory.userLimit := lo
  rw [Thread.blockStep_enter func_am, Fn.__malloc_alloc_meta.b5_eval]
  simp only [r16', r24', r32', r40', lo', and_self, ↓reduceIte]
  refine ⟨?_, ?step, ?a1, ?a2, ?a3, ?a4, ?a5, ?a6, ?a7, ?k⟩
  case step =>
    simp only [Thread.transfer_returned, Thread.ret_nil]
    rfl
  case k => am_regs
  all_goals rfl

/-- Block 6: `get_random_secret`'s default, `libc.auxv`, the scan's start. -/
theorem b6_step (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (r : Readable m libcAuxvAddr 8) (w : Writable image.code m (word v 4 + 8) 8) :
    ∃ v', (blk 6 Fn.__malloc_alloc_meta.b6 v m s).blockStep image =
        .next (blk 8 Fn.__malloc_alloc_meta.b8 v'
          (memStore m (word v 4 + 8) ((word v 4 + 8) * 1103515245)) s) ∧
      word v' 2 = memLoad m libcAuxvAddr 64 ∧ word v' 3 = 0 ∧ word v' 5 = word v 4 + 8 ∧
      (∀ i (hi : i < Reg.count), i ≠ 0 → i ≠ 2 → i ≠ 3 → i ≠ 5 → v'[i] = v[i]) := by
  have w' : Writable image.code m (Value.get 64 v[4] + 8) 8 := w
  rw [Thread.blockStep_enter func_am, Fn.__malloc_alloc_meta.b6_eval]
  simp only [rip3, r, w', ↓reduceIte]
  refine ⟨?_, ?step, ?a, ?b, ?c, ?k⟩
  case step => am_jump
  case a => rfl
  case b => rfl
  case c => rfl
  case k => am_regs

/-- Block 7: the next pair. -/
theorem b7_step (v : Regs) (m : KernelData) (s : List (Frame KernelData)) :
    ∃ v', (blk 7 Fn.__malloc_alloc_meta.b7 v m s).blockStep image =
        .next (blk 8 Fn.__malloc_alloc_meta.b8 v' m s) ∧ word v' 3 = word v 3 + 16 ∧
      (∀ i (hi : i < Reg.count), i ≠ 3 → v'[i] = v[i]) := by
  rw [Thread.blockStep_enter func_am, Fn.__malloc_alloc_meta.b7_eval]
  refine ⟨?_, ?step, ?a, ?k⟩
  case step => am_jump
  case a => rfl
  case k => am_regs

/-- Block 8: the pair's key, the end test. -/
theorem b8_step (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (r : Readable m (word v 2 + word v 3) 8) :
    ∃ v', (blk 8 Fn.__malloc_alloc_meta.b8 v m s).blockStep image =
        .next (if memLoad m (word v 2 + word v 3) 64 = 0 then
            blk 12 Fn.__malloc_alloc_meta.b12 v' m s
          else blk 9 Fn.__malloc_alloc_meta.b9 v' m s) ∧
      word v' 0 = memLoad m (word v 2 + word v 3) 64 ∧
      (∀ i (hi : i < Reg.count), i ≠ 0 → i ≠ 19 → v'[i] = v[i]) := by
  have r' : Readable m (Value.get 64 v[2] + Value.get 64 v[3]) 8 := r
  rw [Thread.blockStep_enter func_am, Fn.__malloc_alloc_meta.b8_eval]
  simp only [r', ↓reduceIte, X86Proofs.Refine.testFlags_ZF, BitVec.and_self]
  by_cases h : memLoad m (word v 2 + word v 3) 64 = 0
  · have h' : memLoad m (Value.get 64 v[2] + Value.get 64 v[3]) 64 = 0 := h
    simp only [h, h', beq_self_eq_true, ↓reduceIte]
    refine ⟨?_, ?step, ?a, ?k⟩
    case step => am_jump
    case a => rfl
    case k => am_regs
  · have h' : ¬memLoad m (Value.get 64 v[2] + Value.get 64 v[3]) 64 = 0 := h
    have hb : (memLoad m (Value.get 64 v[2] + Value.get 64 v[3]) 64 == 0) = false := beq_eq_false_iff_ne.mpr h'
    simp only [h, hb, Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, ?step, ?a, ?k⟩
    case step => am_jump
    case a => rfl
    case k => am_regs

/-- Block 9: `AT_RANDOM`? -/
theorem b9_step (v : Regs) (m : KernelData) (s : List (Frame KernelData)) :
    ∃ v', (blk 9 Fn.__malloc_alloc_meta.b9 v m s).blockStep image =
        .next (if word v 0 = 25 then blk 10 Fn.__malloc_alloc_meta.b10 v' m s
          else blk 7 Fn.__malloc_alloc_meta.b7 v' m s) ∧
      (∀ i (hi : i < Reg.count), i ≠ 19 → v'[i] = v[i]) := by
  rw [Thread.blockStep_enter func_am, Fn.__malloc_alloc_meta.b9_eval]
  simp only [X86Proofs.cmpSpec_ZF]
  by_cases h : word v 0 = 25
  · have h' : Value.get 64 v[0] = 25 := h
    simp only [h, h', beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, ?step, ?k⟩
    case step => am_jump
    case k => am_regs
  · have h' : ¬Value.get 64 v[0] = 25 := h
    have hb : (!(Value.get 64 v[0] == 25)) = true := by rw [beq_eq_false_iff_ne.mpr h']; rfl
    simp only [h, hb, ↓reduceIte]
    refine ⟨?_, ?step, ?k⟩
    case step => am_jump
    case k => am_regs

/-- The return address of the `memcpy` call. -/
theorem pc44 : place___malloc_alloc_meta.pc Fn.__malloc_alloc_meta.code 44 = 0x406a89 := by
  decide +kernel

/-- Block 10: `memcpy(&secret, auxv[i+1] + 8, 8)`. -/
theorem b10_call (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (r : Readable m (word v 2 + word v 3 + 8) 8) (w : Writable image.code m (word v 4 - 8) 8) :
    ∃ u, (blk 10 Fn.__malloc_alloc_meta.b10 v m s).blockStep image = .ofOption
        (Thread.enterFn image "memcpy" u (memStore m (word v 4 - 8) (0x406a89 : BitVec 64))
          (.call "__malloc_alloc_meta" 11 (some ⟨64, 0x406a89⟩) :: s)) ∧
      word u 2 = 8 ∧ word u 4 = word v 4 - 8 ∧
      word u 6 = memLoad m (word v 2 + word v 3 + 8) 64 + 8 ∧ word u 7 = word v 5 ∧
      (∀ i (hi : i < Reg.count), i ≠ 2 → i ≠ 4 → i ≠ 6 → i ≠ 7 → u[i] = v[i]) := by
  have r' : Readable m (Value.get 64 v[2] + Value.get 64 v[3] + 8) 8 := r
  have w' : Writable image.code m (Value.get 64 v[4] - 8) 8 := w
  rw [Thread.blockStep_enter func_am, Fn.__malloc_alloc_meta.b10_eval]
  simp only [r', w', ↓reduceIte, pc44]
  refine ⟨_, rfl, rfl, rfl, rfl, rfl, ?k⟩
  case k => am_regs

/-- Block 11: reload `libc.auxv` after `memcpy`. -/
theorem b11_step (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (r : Readable m libcAuxvAddr 8) :
    ∃ v', (blk 11 Fn.__malloc_alloc_meta.b11 v m s).blockStep image =
        .next (blk 7 Fn.__malloc_alloc_meta.b7 v' m s) ∧ word v' 2 = memLoad m libcAuxvAddr 64 ∧
      (∀ i (hi : i < Reg.count), i ≠ 2 → v'[i] = v[i]) := by
  rw [Thread.blockStep_enter func_am, Fn.__malloc_alloc_meta.b11_eval]
  simp only [rip5, r, ↓reduceIte]
  refine ⟨?_, ?step, ?a, ?k⟩
  case step => am_jump
  case a => rfl
  case k => am_regs

/-- Block 12: `init_done = 1`, `secret` from the stack slot. -/
theorem b12_step (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (w8 : Writable image.code m (ctxAddr + BitVec.ofNat 64 8) 4)
    (r : Readable m (word v 4 + 8) 8) (w0 : Writable image.code m (ctxAddr + BitVec.ofNat 64 0) 8) :
    ∃ v', (blk 12 Fn.__malloc_alloc_meta.b12 v m s).blockStep image =
        .next (blk 1 Fn.__malloc_alloc_meta.b1 v'
          (memStore (memStore m (ctxAddr + BitVec.ofNat 64 8) (1 : BitVec 32)) (ctxAddr + BitVec.ofNat 64 0)
            (memLoad (memStore m (ctxAddr + BitVec.ofNat 64 8) (1 : BitVec 32)) (word v 4 + 8) 64)) s) ∧
      (∀ i (hi : i < Reg.count), i ≠ 0 → v'[i] = v[i]) := by
  have r' : Readable (memStore m (ctxAddr + BitVec.ofNat 64 8) (1 : BitVec 32)) (Value.get 64 v[4] + 8) 8 :=
    r.memStore _ _
  have w0' : Writable image.code (memStore m (ctxAddr + BitVec.ofNat 64 8) (1 : BitVec 32))
      (ctxAddr + BitVec.ofNat 64 0) 8 := w0.memStore _ _
  rw [Thread.blockStep_enter func_am, Fn.__malloc_alloc_meta.b12_eval]
  simp only [rip6, rip7, w8, r', w0', ↓reduceIte]
  refine ⟨?_, ?step, ?k⟩
  case step => am_jump
  case k => am_regs

/-- Block 13: `avail_meta_count`. -/
theorem b13_step (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (r : Readable m (ctxAddr + BitVec.ofNat 64 32) 8) :
    ∃ v', (blk 13 Fn.__malloc_alloc_meta.b13 v m s).blockStep image =
        .next (if memLoad m (ctxAddr + BitVec.ofNat 64 32) 64 = 0 then
            blk 16 Fn.__malloc_alloc_meta.b16 v' m s
          else blk 14 Fn.__malloc_alloc_meta.b14 v' m s) ∧
      word v' 0 = memLoad m (ctxAddr + BitVec.ofNat 64 32) 64 ∧
      (∀ i (hi : i < Reg.count), i ≠ 0 → i ≠ 19 → v'[i] = v[i]) := by
  rw [Thread.blockStep_enter func_am, Fn.__malloc_alloc_meta.b13_eval]
  simp only [rip8, r, ↓reduceIte, X86Proofs.Refine.testFlags_ZF, BitVec.and_self]
  by_cases h : memLoad m (ctxAddr + BitVec.ofNat 64 32) 64 = 0
  · simp only [h, beq_self_eq_true, ↓reduceIte]
    refine ⟨?_, ?step, ?a, ?k⟩
    case step => am_jump
    case a => rfl
    case k => am_regs
  · have hb : (memLoad m (ctxAddr + BitVec.ofNat 64 32) 64 == 0) = false := by simpa using h
    simp only [h, hb, Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, ?step, ?a, ?k⟩
    case step => am_jump
    case a => rfl
    case k => am_regs

/-- Block 14: `avail_meta`, the count less one. -/
theorem b14_step (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (r : Readable m (ctxAddr + BitVec.ofNat 64 24) 8) :
    ∃ v', (blk 14 Fn.__malloc_alloc_meta.b14 v m s).blockStep image =
        .next (blk 15 Fn.__malloc_alloc_meta.b15 v' m s) ∧
      word v' 0 = word v 0 - 1 ∧ word v' 3 = memLoad m (ctxAddr + BitVec.ofNat 64 24) 64 ∧
      (∀ i (hi : i < Reg.count), i ≠ 0 → i ≠ 3 → v'[i] = v[i]) := by
  rw [Thread.blockStep_enter func_am, Fn.__malloc_alloc_meta.b14_eval]
  simp only [rip9, r, ↓reduceIte]
  refine ⟨?_, ?step, ?a, ?b, ?k⟩
  case step => am_jump
  case a => rfl
  case b => rfl
  case k => am_regs

/-- The stores of block 15: the count, `avail_meta + 40`, the slot's 16 bytes. -/
noncomputable abbrev issue3 (m : KernelData) (v : Regs) : KernelData :=
  memStore (memStore (memStore m (ctxAddr + BitVec.ofNat 64 32) (word v 0))
    (ctxAddr + BitVec.ofNat 64 24) (word v 3 + 40)) (word v 3) (0 : BitVec 128)

/-- Block 15: store the count and `avail_meta + 40`, clear the slot. -/
theorem b15_step (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (w32 : Writable image.code m (ctxAddr + BitVec.ofNat 64 32) 8)
    (w24 : Writable image.code m (ctxAddr + BitVec.ofNat 64 24) 8)
    (w : Writable image.code m (word v 3) 16) :
    ∃ v', (blk 15 Fn.__malloc_alloc_meta.b15 v m s).blockStep image =
        .next (blk 5 Fn.__malloc_alloc_meta.b5 v' (issue3 m v) s) ∧
      (∀ i (hi : i < Reg.count), i ≠ 0 → i ≠ 23 → v'[i] = v[i]) := by
  have w24' : Writable image.code (memStore m (ctxAddr + BitVec.ofNat 64 32) (Value.get 64 v[0]))
      (ctxAddr + BitVec.ofNat 64 24) 8 := w24.memStore _ _
  have w' : Writable image.code (memStore (memStore m (ctxAddr + BitVec.ofNat 64 32) (Value.get 64 v[0]))
      (ctxAddr + BitVec.ofNat 64 24) (Value.get 64 v[3] + 40)) (Value.get 64 v[3]) 16 :=
    (w.memStore _ _).memStore _ _
  rw [Thread.blockStep_enter func_am, Fn.__malloc_alloc_meta.b15_eval]
  simp only [rip10, rip11, w32, w24', w', ↓reduceIte]
  refine ⟨?_, ?step, ?k⟩
  case step => am_jump
  case k => am_regs


/-- Block 16: `avail_meta_area_count`. -/
theorem b16_step (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (r : Readable m (ctxAddr + BitVec.ofNat 64 40) 8) :
    ∃ v', (blk 16 Fn.__malloc_alloc_meta.b16 v m s).blockStep image =
        .next (if memLoad m (ctxAddr + BitVec.ofNat 64 40) 64 = 0 then
            blk 21 Fn.__malloc_alloc_meta.b21 v' m s
          else blk 17 Fn.__malloc_alloc_meta.b17 v' m s) ∧
      word v' 12 = memLoad m (ctxAddr + BitVec.ofNat 64 40) 64 ∧
      (∀ i (hi : i < Reg.count), i ≠ 12 → i ≠ 19 → v'[i] = v[i]) := by
  rw [Thread.blockStep_enter func_am, Fn.__malloc_alloc_meta.b16_eval]
  simp only [rip12, r, ↓reduceIte, X86Proofs.Refine.testFlags_ZF, BitVec.and_self]
  by_cases h : memLoad m (ctxAddr + BitVec.ofNat 64 40) 64 = 0
  · simp only [h, beq_self_eq_true, ↓reduceIte]
    refine ⟨?_, ?step, ?a, ?k⟩
    case step => am_jump
    case a => rfl
    case k => am_regs
  · have hb : (memLoad m (ctxAddr + BitVec.ofNat 64 40) 64 == 0) = false := beq_eq_false_iff_ne.mpr h
    simp only [h, hb, Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, ?step, ?a, ?k⟩
    case step => am_jump
    case a => rfl
    case k => am_regs

/-- Block 17: `p = avail_meta_areas`, the count less one, the alignment test. -/
theorem b17_step (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (r : Readable m (ctxAddr + BitVec.ofNat 64 72) 8) :
    ∃ v', (blk 17 Fn.__malloc_alloc_meta.b17 v m s).blockStep image =
        .next (if (memLoad m (ctxAddr + BitVec.ofNat 64 72) 64).setWidth 32 &&& 4095 = 0 then
            blk 18 Fn.__malloc_alloc_meta.b18 v' m s
          else blk 31 Fn.__malloc_alloc_meta.b31 v' m s) ∧
      word v' 5 = memLoad m (ctxAddr + BitVec.ofNat 64 72) 64 ∧ word v' 12 = word v 12 - 1 ∧
      (∀ i (hi : i < Reg.count), i ≠ 5 → i ≠ 12 → i ≠ 19 → v'[i] = v[i]) := by
  rw [Thread.blockStep_enter func_am, Fn.__malloc_alloc_meta.b17_eval]
  simp only [rip13, r, ↓reduceIte, X86Proofs.Refine.testFlags_ZF]
  by_cases h : (memLoad m (ctxAddr + BitVec.ofNat 64 72) 64).setWidth 32 &&& 4095 = 0
  · simp only [h, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, ?step, ?a, ?b, ?k⟩
    case step => am_jump
    case a => rfl
    case b => rfl
    case k => am_regs
  · have hb : ((memLoad m (ctxAddr + BitVec.ofNat 64 72) 64).setWidth 32 &&& 4095 == 0) = false :=
      beq_eq_false_iff_ne.mpr h
    simp only [h, hb, Bool.not_false, ↓reduceIte]
    refine ⟨?_, ?step, ?a, ?b, ?k⟩
    case step => am_jump
    case a => rfl
    case b => rfl
    case k => am_regs

theorem pc72 : place___malloc_alloc_meta.pc Fn.__malloc_alloc_meta.code 72 = 0x406b17 := by
  decide +kernel

/-- Block 18: `__mprotect(p, 4096, PROT_READ|PROT_WRITE)`. -/
theorem b18_call (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (w : Writable image.code m (word v 4 - 8) 8) :
    ∃ u, (blk 18 Fn.__malloc_alloc_meta.b18 v m s).blockStep image = .ofOption
        (Thread.enterFn image "__mprotect" u (memStore m (word v 4 - 8) (0x406b17 : BitVec 64))
          (.call "__malloc_alloc_meta" 19 (some ⟨64, 0x406b17⟩) :: s)) ∧
      word u 2 = 3 ∧ word u 4 = word v 4 - 8 ∧ word u 6 = 4096 ∧ word u 7 = word v 5 ∧
      (∀ i (hi : i < Reg.count), i ≠ 2 → i ≠ 4 → i ≠ 6 → i ≠ 7 → u[i] = v[i]) := by
  have w' : Writable image.code m (Value.get 64 v[4] - 8) 8 := w
  rw [Thread.blockStep_enter func_am, Fn.__malloc_alloc_meta.b18_eval]
  simp only [w', ↓reduceIte, pc72]
  refine ⟨_, rfl, rfl, rfl, rfl, rfl, ?k⟩
  case k => am_regs

/-- Block 19: the result of `__mprotect`. -/
theorem b19_step (v : Regs) (m : KernelData) (s : List (Frame KernelData)) :
    ∃ v', (blk 19 Fn.__malloc_alloc_meta.b19 v m s).blockStep image =
        .next (if (word v 0).setWidth 32 = 0 then blk 20 Fn.__malloc_alloc_meta.b20 v' m s
          else blk 41 Fn.__malloc_alloc_meta.b41 v' m s) ∧
      (∀ i (hi : i < Reg.count), i ≠ 19 → v'[i] = v[i]) := by
  rw [Thread.blockStep_enter func_am, Fn.__malloc_alloc_meta.b19_eval]
  simp only [X86Proofs.Refine.testFlags_ZF, BitVec.and_self]
  by_cases h : (word v 0).setWidth 32 = 0
  · have h' : (Value.get 64 v[0]).setWidth 32 = 0 := h
    simp only [h, h', beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, ?step, ?k⟩
    case step => am_jump
    case k => am_regs
  · have h' : ¬(Value.get 64 v[0]).setWidth 32 = 0 := h
    have hb : ((Value.get 64 v[0]).setWidth 32 == 0) = false := beq_eq_false_iff_ne.mpr h'
    simp only [h, hb, Bool.not_false, ↓reduceIte]
    refine ⟨?_, ?step, ?k⟩
    case step => am_jump
    case k => am_regs

/-- Block 20: reload the count, less one. -/
theorem b20_step (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (r : Readable m (ctxAddr + BitVec.ofNat 64 40) 8) :
    ∃ v', (blk 20 Fn.__malloc_alloc_meta.b20 v m s).blockStep image =
        .next (blk 31 Fn.__malloc_alloc_meta.b31 v' m s) ∧
      word v' 0 = memLoad m (ctxAddr + BitVec.ofNat 64 40) 64 ∧
      word v' 12 = memLoad m (ctxAddr + BitVec.ofNat 64 40) 64 - 1 ∧
      (∀ i (hi : i < Reg.count), i ≠ 0 → i ≠ 12 → v'[i] = v[i]) := by
  rw [Thread.blockStep_enter func_am, Fn.__malloc_alloc_meta.b20_eval]
  simp only [rip15, r, ↓reduceIte]
  refine ⟨?_, ?step, ?a, ?b, ?k⟩
  case step => am_jump
  case a => rfl
  case b => rfl
  case k => am_regs

/-- Block 21: `ctx.brk == -1`? -/
theorem b21_step (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (r : Readable m (ctxAddr + BitVec.ofNat 64 920) 8) :
    ∃ v', (blk 21 Fn.__malloc_alloc_meta.b21 v m s).blockStep image =
        .next (if memLoad m (ctxAddr + BitVec.ofNat 64 920) 64 = BitVec.allOnes 64 then
            blk 27 Fn.__malloc_alloc_meta.b27 v' m s
          else blk 22 Fn.__malloc_alloc_meta.b22 v' m s) ∧
      word v' 0 = memLoad m (ctxAddr + BitVec.ofNat 64 920) 64 ∧
      (∀ i (hi : i < Reg.count), i ≠ 0 → i ≠ 19 → v'[i] = v[i]) := by
  have e : (18446744073709551615 : BitVec 64) = BitVec.allOnes 64 := by decide
  rw [Thread.blockStep_enter func_am, Fn.__malloc_alloc_meta.b21_eval]
  simp only [rip16, r, ↓reduceIte, X86Proofs.cmpSpec_ZF, e]
  by_cases h : memLoad m (ctxAddr + BitVec.ofNat 64 920) 64 = BitVec.allOnes 64
  · simp only [h, beq_self_eq_true, ↓reduceIte]
    refine ⟨?_, ?step, ?a, ?k⟩
    case step => am_jump
    case a => rfl
    case k => am_regs
  · have hb : (memLoad m (ctxAddr + BitVec.ofNat 64 920) 64 == BitVec.allOnes 64) = false :=
      beq_eq_false_iff_ne.mpr h
    simp only [h, hb, Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, ?step, ?a, ?k⟩
    case step => am_jump
    case a => rfl
    case k => am_regs

/-- Block 22: `ctx.brk == 0`? -/
theorem b22_step (v : Regs) (m : KernelData) (s : List (Frame KernelData)) :
    ∃ v', (blk 22 Fn.__malloc_alloc_meta.b22 v m s).blockStep image =
        .next (if word v 0 = 0 then blk 34 Fn.__malloc_alloc_meta.b34 v' m s
          else blk 23 Fn.__malloc_alloc_meta.b23 v' m s) ∧
      (∀ i (hi : i < Reg.count), i ≠ 19 → v'[i] = v[i]) := by
  rw [Thread.blockStep_enter func_am, Fn.__malloc_alloc_meta.b22_eval]
  simp only [X86Proofs.Refine.testFlags_ZF, BitVec.and_self]
  by_cases h : word v 0 = 0
  · have h' : Value.get 64 v[0] = 0 := h
    simp only [h, h', beq_self_eq_true, ↓reduceIte]
    refine ⟨?_, ?step, ?k⟩
    case step => am_jump
    case k => am_regs
  · have h' : ¬Value.get 64 v[0] = 0 := h
    have hb : (Value.get 64 v[0] == 0) = false := beq_eq_false_iff_ne.mpr h'
    simp only [h, hb, Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, ?step, ?k⟩
    case step => am_jump
    case k => am_regs

/-- Block 23: `brk(ctx.brk + 4096)`'s registers. -/
theorem b23_step (v : Regs) (m : KernelData) (s : List (Frame KernelData)) :
    ∃ v', (blk 23 Fn.__malloc_alloc_meta.b23 v m s).blockStep image =
        .next (blk 24 Fn.__malloc_alloc_meta.b24 v' m s) ∧
      word v' 0 = 12 ∧ word v' 7 = word v 0 + 4096 ∧
      (∀ i (hi : i < Reg.count), i ≠ 0 → i ≠ 7 → v'[i] = v[i]) := by
  rw [Thread.blockStep_enter func_am, Fn.__malloc_alloc_meta.b23_eval]
  refine ⟨?_, ?step, ?a, ?b, ?k⟩
  case step => am_jump
  case a => rfl
  case b => rfl
  case k => am_regs

/-- Block 24: the `syscall` (`brk`). -/
theorem b24_kernel (v : Regs) (m : KernelData) (s : List (Frame KernelData)) :
    ∃ raw, (blk 24 Fn.__malloc_alloc_meta.b24 v m s).step image =
        .kernel raw m (.block "__malloc_alloc_meta" 24 25 s) ∧
      ∀ i (hi : i < Reg.count), Live (Fn.__malloc_alloc_meta.live 24) i → raw[i] = v[i] := by
  refine ⟨?_, ?step, ?_⟩
  case step =>
    rw [Thread.step_last (t := blk 24 Fn.__malloc_alloc_meta.b24 v m s) func_am
      (by change ¬ 0 + 1 < (Fn.__malloc_alloc_meta.counts 24).length; decide)]
    change Thread.transfer image _ _ _ ((Fn.__malloc_alloc_meta.b24 place___malloc_alloc_meta).eval _ v m) = _
    rw [Fn.__malloc_alloc_meta.b24_eval]
    rfl
  intro i hi _
  replace hi : i < 55 := hi
  iterate 55 (cases ‹Nat› <;> first | rfl | (exfalso; omega) | skip)

/-- Block 25: `brk` answered the new break? -/
theorem b25_step (v : Regs) (m : KernelData) (s : List (Frame KernelData)) :
    ∃ v', (blk 25 Fn.__malloc_alloc_meta.b25 v m s).blockStep image =
        .next (if word v 7 = word v 0 then blk 40 Fn.__malloc_alloc_meta.b40 v' m s
          else blk 26 Fn.__malloc_alloc_meta.b26 v' m s) ∧
      word v' 5 = word v 0 ∧ (∀ i (hi : i < Reg.count), i ≠ 5 → i ≠ 19 → v'[i] = v[i]) := by
  rw [Thread.blockStep_enter func_am, Fn.__malloc_alloc_meta.b25_eval]
  simp only [X86Proofs.cmpSpec_ZF]
  by_cases h : word v 7 = word v 0
  · have hb : (Value.get 64 v[7] == Value.get 64 v[0]) = true := beq_iff_eq.mpr h
    simp only [eq_true h, hb, ↓reduceIte]
    refine ⟨?_, ?step, ?a, ?k⟩
    case step => am_jump
    case a => rfl
    case k => am_regs
  · have h' : ¬Value.get 64 v[7] = Value.get 64 v[0] := h
    have hb : (Value.get 64 v[7] == Value.get 64 v[0]) = false := beq_eq_false_iff_ne.mpr h'
    simp only [eq_false h, hb, Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, ?step, ?a, ?k⟩
    case step => am_jump
    case a => rfl
    case k => am_regs

/-- Block 26: `brk` failed: `ctx.brk = -1`, the count reloaded. -/
theorem b26_step (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (r : Readable m (ctxAddr + BitVec.ofNat 64 40) 8) (w : Writable image.code m (ctxAddr + BitVec.ofNat 64 920) 8) :
    ∃ v', (blk 26 Fn.__malloc_alloc_meta.b26 v m s).blockStep image =
        .next (if memLoad m (ctxAddr + BitVec.ofNat 64 40) 64 = 0 then
            blk 27 Fn.__malloc_alloc_meta.b27 v'
              (memStore m (ctxAddr + BitVec.ofNat 64 920) (BitVec.allOnes 64)) s
          else blk 17 Fn.__malloc_alloc_meta.b17 v'
              (memStore m (ctxAddr + BitVec.ofNat 64 920) (BitVec.allOnes 64)) s) ∧
      word v' 12 = memLoad m (ctxAddr + BitVec.ofNat 64 40) 64 ∧
      (∀ i (hi : i < Reg.count), i ≠ 12 → i ≠ 19 → v'[i] = v[i]) := by
  have e : (18446744073709551615 : BitVec 64) = BitVec.allOnes 64 := by decide
  rw [Thread.blockStep_enter func_am, Fn.__malloc_alloc_meta.b26_eval]
  simp only [rip17, rip18, r, w, ↓reduceIte, X86Proofs.Refine.testFlags_ZF, BitVec.and_self, e]
  by_cases h : memLoad m (ctxAddr + BitVec.ofNat 64 40) 64 = 0
  · simp only [h, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, ?step, ?a, ?k⟩
    case step => am_jump
    case a => rfl
    case k => am_regs
  · have hb : (memLoad m (ctxAddr + BitVec.ofNat 64 40) 64 == 0) = false := beq_eq_false_iff_ne.mpr h
    simp only [h, hb, Bool.not_false, ↓reduceIte]
    refine ⟨?_, ?step, ?a, ?k⟩
    case step => am_jump
    case a => rfl
    case k => am_regs

theorem pc103 : place___malloc_alloc_meta.pc Fn.__malloc_alloc_meta.code 103 = 0x406ba8 := by
  decide +kernel

/-- The reserve's page count, `2 << meta_alloc_shift`. -/
noncomputable abbrev resPages (m : KernelData) : BitVec 64 :=
  2 <<< shiftCount 64 ((memLoad m (ctxAddr + BitVec.ofNat 64 48) 64).setWidth 8)

/-- Block 27: `__mmap(0, n << 12, PROT_NONE, MAP_PRIVATE|MAP_ANONYMOUS, -1, 0)`. -/
theorem b27_call (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (r : Readable m (ctxAddr + BitVec.ofNat 64 48) 8) (w : Writable image.code m (word v 4 - 8) 8) :
    ∃ u, (blk 27 Fn.__malloc_alloc_meta.b27 v m s).blockStep image = .ofOption
        (Thread.enterFn image "__mmap" u (memStore m (word v 4 - 8) (0x406ba8 : BitVec 64))
          (.call "__malloc_alloc_meta" 28 (some ⟨64, 0x406ba8⟩) :: s)) ∧
      word u 1 = 34 ∧ word u 2 = 0 ∧ word u 4 = word v 4 - 8 ∧ word u 6 = resPages m <<< 12 ∧
      word u 7 = 0 ∧ word u 8 = 4294967295 ∧ word u 9 = 0 ∧ word u 12 = resPages m ∧
      (∀ i (hi : i < Reg.count), i ≠ 1 → i ≠ 2 → i ≠ 4 → i ≠ 6 → i ≠ 7 → i ≠ 8 → i ≠ 9 → i ≠ 12 →
        u[i] = v[i]) := by
  have w' : Writable image.code m (Value.get 64 v[4] - 8) 8 := w
  rw [Thread.blockStep_enter func_am, Fn.__malloc_alloc_meta.b27_eval]
  simp only [rip19, r, w', ↓reduceIte, pc103]
  refine ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?k⟩
  case k => am_regs

/-- Block 28: `MAP_FAILED`? -/
theorem b28_step (v : Regs) (m : KernelData) (s : List (Frame KernelData)) :
    ∃ v', (blk 28 Fn.__malloc_alloc_meta.b28 v m s).blockStep image =
        .next (if word v 0 = BitVec.allOnes 64 then blk 5 Fn.__malloc_alloc_meta.b5 v' m s
          else blk 29 Fn.__malloc_alloc_meta.b29 v' m s) ∧
      (∀ i (hi : i < Reg.count), i ≠ 19 → v'[i] = v[i]) := by
  have e : (18446744073709551615 : BitVec 64) = BitVec.allOnes 64 := by decide
  rw [Thread.blockStep_enter func_am, Fn.__malloc_alloc_meta.b28_eval]
  simp only [X86Proofs.cmpSpec_ZF, e]
  by_cases h : word v 0 = BitVec.allOnes 64
  · have h' : Value.get 64 v[0] = BitVec.allOnes 64 := h
    simp only [h, h', beq_self_eq_true, ↓reduceIte]
    refine ⟨?_, ?step, ?k⟩
    case step => am_jump
    case k => am_regs
  · have h' : ¬Value.get 64 v[0] = BitVec.allOnes 64 := h
    have hb : (Value.get 64 v[0] == BitVec.allOnes 64) = false := beq_eq_false_iff_ne.mpr h'
    simp only [h, hb, Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, ?step, ?k⟩
    case step => am_jump
    case k => am_regs

/-- The stores of block 29: `meta_alloc_shift + 1`, the reserve after the guard page, its count. -/
noncomputable abbrev res3 (m : KernelData) (v : Regs) : KernelData :=
  memStore (memStore (memStore m (ctxAddr + BitVec.ofNat 64 48)
    (memLoad m (ctxAddr + BitVec.ofNat 64 48) 64 + 1)) (ctxAddr + BitVec.ofNat 64 72) (word v 0 + 4096))
    (ctxAddr + BitVec.ofNat 64 40) (word v 12 - 1)

/-- Block 29: the new reserve recorded; the alignment test. -/
theorem b29_step (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (w48 : Writable image.code m (ctxAddr + BitVec.ofNat 64 48) 8)
    (w72 : Writable image.code m (ctxAddr + BitVec.ofNat 64 72) 8)
    (w40 : Writable image.code m (ctxAddr + BitVec.ofNat 64 40) 8) :
    ∃ v', (blk 29 Fn.__malloc_alloc_meta.b29 v m s).blockStep image =
        .next (if (word v 0 + 4096).setWidth 32 &&& 4095 = 0 then
            blk 18 Fn.__malloc_alloc_meta.b18 v' (res3 m v) s
          else blk 30 Fn.__malloc_alloc_meta.b30 v' (res3 m v) s) ∧
      word v' 0 = word v 12 - 1 ∧ word v' 5 = word v 0 + 4096 ∧
      (∀ i (hi : i < Reg.count), i ≠ 0 → i ≠ 5 → i ≠ 19 → v'[i] = v[i]) := by
  have w72' : Writable image.code (memStore m (ctxAddr + BitVec.ofNat 64 48)
      (memLoad m (ctxAddr + BitVec.ofNat 64 48) 64 + 1)) (ctxAddr + BitVec.ofNat 64 72) 8 := w72.memStore _ _
  have w40' : Writable image.code (memStore (memStore m (ctxAddr + BitVec.ofNat 64 48)
      (memLoad m (ctxAddr + BitVec.ofNat 64 48) 64 + 1)) (ctxAddr + BitVec.ofNat 64 72)
        (Value.get 64 v[0] + 4096)) (ctxAddr + BitVec.ofNat 64 40) 8 := (w40.memStore _ _).memStore _ _
  rw [Thread.blockStep_enter func_am, Fn.__malloc_alloc_meta.b29_eval]
  simp only [rip21, rip22, rip23, w48, w72', w40', ↓reduceIte, X86Proofs.Refine.testFlags_ZF]
  by_cases h : (word v 0 + 4096).setWidth 32 &&& 4095 = 0
  · have h' : (Value.get 64 v[0] + 4096).setWidth 32 &&& 4095 = 0 := h
    simp only [h, h', beq_self_eq_true, ↓reduceIte]
    refine ⟨?_, ?step, ?a, ?b, ?k⟩
    case step => am_jump
    case a => rfl
    case b => rfl
    case k => am_regs
  · have h' : ¬(Value.get 64 v[0] + 4096).setWidth 32 &&& 4095 = 0 := h
    have hb : ((Value.get 64 v[0] + 4096).setWidth 32 &&& 4095 == 0) = false := beq_eq_false_iff_ne.mpr h'
    simp only [h, hb, Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, ?step, ?a, ?b, ?k⟩
    case step => am_jump
    case a => rfl
    case b => rfl
    case k => am_regs

/-- Block 30: an unaligned reserve (unreachable: `mmap` answers page-aligned). -/
theorem b30_step (v : Regs) (m : KernelData) (s : List (Frame KernelData)) :
    ∃ v', (blk 30 Fn.__malloc_alloc_meta.b30 v m s).blockStep image =
        .next (blk 31 Fn.__malloc_alloc_meta.b31 v' m s) ∧ word v' 12 = word v 12 - 2 ∧
      (∀ i (hi : i < Reg.count), i ≠ 12 → v'[i] = v[i]) := by
  rw [Thread.blockStep_enter func_am, Fn.__malloc_alloc_meta.b30_eval]
  refine ⟨?_, ?step, ?a, ?k⟩
  case step => am_jump
  case a => rfl
  case k => am_regs

/-- The stores of block 31: the area count and `avail_meta_areas = p + 4096`. -/
noncomputable abbrev take2 (m : KernelData) (v : Regs) : KernelData :=
  memStore (memStore m (ctxAddr + BitVec.ofNat 64 40) (word v 12)) (ctxAddr + BitVec.ofNat 64 72)
    (word v 5 + 4096)

/-- Block 31: the area taken from the reserve; `meta_area_tail`. -/
theorem b31_step (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (w40 : Writable image.code m (ctxAddr + BitVec.ofNat 64 40) 8)
    (w72 : Writable image.code m (ctxAddr + BitVec.ofNat 64 72) 8)
    (r64 : Readable m (ctxAddr + BitVec.ofNat 64 64) 8) :
    ∃ v', (blk 31 Fn.__malloc_alloc_meta.b31 v m s).blockStep image =
        .next (if memLoad (take2 m v) (ctxAddr + BitVec.ofNat 64 64) 64 = 0 then
            blk 44 Fn.__malloc_alloc_meta.b44 v' (take2 m v) s
          else blk 32 Fn.__malloc_alloc_meta.b32 v' (take2 m v) s) ∧
      word v' 0 = memLoad (take2 m v) (ctxAddr + BitVec.ofNat 64 64) 64 ∧
      (∀ i (hi : i < Reg.count), i ≠ 0 → i ≠ 19 → v'[i] = v[i]) := by
  have w72' : Writable image.code (memStore m (ctxAddr + BitVec.ofNat 64 40) (Value.get 64 v[12]))
      (ctxAddr + BitVec.ofNat 64 72) 8 := w72.memStore _ _
  have r64' : Readable (take2 m v) (ctxAddr + BitVec.ofNat 64 64) 8 := (r64.memStore _ _).memStore _ _
  rw [Thread.blockStep_enter func_am, Fn.__malloc_alloc_meta.b31_eval]
  simp only [rip24, rip25, rip26, w40, w72', ↓reduceIte, X86Proofs.Refine.testFlags_ZF, BitVec.and_self]
  simp only [take2, word] at r64'
  simp only [r64', ↓reduceIte]
  by_cases h : memLoad (take2 m v) (ctxAddr + BitVec.ofNat 64 64) 64 = 0
  · have h' : memLoad (memStore (memStore m (ctxAddr + BitVec.ofNat 64 40) (Value.get 64 v[12]))
        (ctxAddr + BitVec.ofNat 64 72) (Value.get 64 v[5] + 4096)) (ctxAddr + BitVec.ofNat 64 64) 64 = 0 := h
    simp only [h, h', beq_self_eq_true, ↓reduceIte]
    refine ⟨?_, ?step, ?a, ?k⟩
    case step => am_jump
    case a => rfl
    case k => am_regs
  · have h' : ¬memLoad (memStore (memStore m (ctxAddr + BitVec.ofNat 64 40) (Value.get 64 v[12]))
        (ctxAddr + BitVec.ofNat 64 72) (Value.get 64 v[5] + 4096)) (ctxAddr + BitVec.ofNat 64 64) 64 = 0 := h
    have hb : (memLoad (memStore (memStore m (ctxAddr + BitVec.ofNat 64 40) (Value.get 64 v[12]))
        (ctxAddr + BitVec.ofNat 64 72) (Value.get 64 v[5] + 4096)) (ctxAddr + BitVec.ofNat 64 64) 64 == 0) = false :=
      beq_eq_false_iff_ne.mpr h'
    simp only [h, hb, Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, ?step, ?a, ?k⟩
    case step => am_jump
    case a => rfl
    case k => am_regs

/-- Block 32: `meta_area_tail->next = p`. -/
theorem b32_step (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (w : Writable image.code m (word v 0 + 8) 8) :
    ∃ v', (blk 32 Fn.__malloc_alloc_meta.b32 v m s).blockStep image =
        .next (blk 33 Fn.__malloc_alloc_meta.b33 v' (memStore m (word v 0 + 8) (word v 5)) s) ∧
      (∀ i (hi : i < Reg.count), v'[i] = v[i]) := by
  have w' : Writable image.code m (Value.get 64 v[0] + 8) 8 := w
  rw [Thread.blockStep_enter func_am, Fn.__malloc_alloc_meta.b32_eval]
  simp only [w', ↓reduceIte]
  refine ⟨?_, ?step, ?k⟩
  case step => am_jump
  case k => am_regs

/-- Block 33's first stores: `meta_area_tail = p`, `p->check = secret`. -/
noncomputable abbrev link2 (m : KernelData) (v : Regs) : KernelData :=
  memStore (memStore m (ctxAddr + BitVec.ofNat 64 64) (word v 5)) (word v 5)
    (memLoad m (ctxAddr + BitVec.ofNat 64 0) 64)

/-- Block 33's third store: `p->nslots = 101`. -/
noncomputable abbrev link3 (m : KernelData) (v : Regs) : KernelData :=
  memStore (link2 m v) (word v 5 + 16) (101 : BitVec 32)

/-- Block 33: link the area, `check`, `nslots`; the first slot and the count to block 15. -/
theorem b33_step (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (r0 : Readable m (ctxAddr + BitVec.ofNat 64 0) 8) (w64 : Writable image.code m (ctxAddr + BitVec.ofNat 64 64) 8)
    (r64 : Readable m (ctxAddr + BitVec.ofNat 64 64) 8) (wp : Writable image.code m (word v 5) 8)
    (wn : Writable image.code m (word v 5 + 16) 4)
    (t2 : memLoad (link2 m v) (ctxAddr + BitVec.ofNat 64 64) 64 = word v 5)
    (t3 : memLoad (link3 m v) (ctxAddr + BitVec.ofNat 64 64) 64 = word v 5) :
    ∃ v', (blk 33 Fn.__malloc_alloc_meta.b33 v m s).blockStep image =
        .next (blk 15 Fn.__malloc_alloc_meta.b15 v' (link3 m v) s) ∧
      word v' 0 = 100 ∧ word v' 3 = word v 5 + 24 ∧
      (∀ i (hi : i < Reg.count), i ≠ 0 → i ≠ 3 → v'[i] = v[i]) := by
  have wp' : Writable image.code (memStore m (ctxAddr + BitVec.ofNat 64 64) (Value.get 64 v[5]))
      (Value.get 64 v[5]) 8 := wp.memStore _ _
  have r2 : Readable (link2 m v) (ctxAddr + BitVec.ofNat 64 64) 8 := (r64.memStore _ _).memStore _ _
  have wn' : Writable image.code (link2 m v) (word v 5 + 16) 4 := (wn.memStore _ _).memStore _ _
  have r3 : Readable (link3 m v) (ctxAddr + BitVec.ofNat 64 64) 8 := r2.memStore _ _
  simp only [link3, link2, word] at r2 wn' r3 t2 t3
  rw [Thread.blockStep_enter func_am, Fn.__malloc_alloc_meta.b33_eval]
  simp only [rip27, rip28, rip29, rip30, r0, w64, wp', ↓reduceIte]
  simp only [t2, r2, wn', ↓reduceIte]
  simp only [t3, r3, ↓reduceIte]
  refine ⟨?_, ?step, ?a, ?b, ?k⟩
  case step => am_jump
  case a => rfl
  case b => rfl
  case k => am_regs

/-- Block 34: `brk(0)`'s registers. -/
theorem b34_step (v : Regs) (m : KernelData) (s : List (Frame KernelData)) :
    ∃ v', (blk 34 Fn.__malloc_alloc_meta.b34 v m s).blockStep image =
        .next (blk 35 Fn.__malloc_alloc_meta.b35 v' m s) ∧
      word v' 0 = 12 ∧ word v' 2 = 12 ∧ word v' 7 = word v 12 ∧
      (∀ i (hi : i < Reg.count), i ≠ 0 → i ≠ 2 → i ≠ 7 → v'[i] = v[i]) := by
  rw [Thread.blockStep_enter func_am, Fn.__malloc_alloc_meta.b34_eval]
  refine ⟨?_, ?step, ?a, ?b, ?c, ?k⟩
  case step => am_jump
  case a => rfl
  case b => rfl
  case c => rfl
  case k => am_regs

/-- Block 35: the `syscall` (`brk(0)`). -/
theorem b35_kernel (v : Regs) (m : KernelData) (s : List (Frame KernelData)) :
    ∃ raw, (blk 35 Fn.__malloc_alloc_meta.b35 v m s).step image =
        .kernel raw m (.block "__malloc_alloc_meta" 35 36 s) ∧
      ∀ i (hi : i < Reg.count), Live (Fn.__malloc_alloc_meta.live 35) i → raw[i] = v[i] := by
  refine ⟨?_, ?step, ?_⟩
  case step =>
    rw [Thread.step_last (t := blk 35 Fn.__malloc_alloc_meta.b35 v m s) func_am
      (by change ¬ 0 + 1 < (Fn.__malloc_alloc_meta.counts 35).length; decide)]
    change Thread.transfer image _ _ _ ((Fn.__malloc_alloc_meta.b35 place___malloc_alloc_meta).eval _ v m) = _
    rw [Fn.__malloc_alloc_meta.b35_eval]
    rfl
  intro i hi _
  replace hi : i < 55 := hi
  iterate 55 (cases ‹Nat› <;> first | rfl | (exfalso; omega) | skip)

/-- The initial break rounded up to a page. -/
def brkAlign (x : BitVec 64) : BitVec 64 := ((-x).setWidth 32 &&& 4095).setWidth 64 + x

/-- Block 36: `ctx.brk = align(brk(0))`, `brk(ctx.brk + 8192)`'s registers. -/
theorem b36_step (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (w : Writable image.code m (ctxAddr + BitVec.ofNat 64 920) 8) :
    ∃ v', (blk 36 Fn.__malloc_alloc_meta.b36 v m s).blockStep image =
        .next (blk 37 Fn.__malloc_alloc_meta.b37 v'
          (memStore m (ctxAddr + BitVec.ofNat 64 920) (brkAlign (word v 0))) s) ∧
      word v' 0 = word v 2 ∧ word v' 5 = brkAlign (word v 0) + 8192 ∧
      word v' 7 = brkAlign (word v 0) + 8192 ∧
      (∀ i (hi : i < Reg.count), i ≠ 0 → i ≠ 5 → i ≠ 7 → v'[i] = v[i]) := by
  rw [Thread.blockStep_enter func_am, Fn.__malloc_alloc_meta.b36_eval]
  simp only [rip31, w, ↓reduceIte]
  refine ⟨?_, ?step, ?a, ?b, ?c, ?k⟩
  case step => am_jump
  case a => rfl
  case b => rfl
  case c => rfl
  case k => am_regs

/-- Block 37: the `syscall` (`brk(ctx.brk + 8192)`). -/
theorem b37_kernel (v : Regs) (m : KernelData) (s : List (Frame KernelData)) :
    ∃ raw, (blk 37 Fn.__malloc_alloc_meta.b37 v m s).step image =
        .kernel raw m (.block "__malloc_alloc_meta" 37 38 s) ∧
      ∀ i (hi : i < Reg.count), Live (Fn.__malloc_alloc_meta.live 37) i → raw[i] = v[i] := by
  refine ⟨?_, ?step, ?_⟩
  case step =>
    rw [Thread.step_last (t := blk 37 Fn.__malloc_alloc_meta.b37 v m s) func_am
      (by change ¬ 0 + 1 < (Fn.__malloc_alloc_meta.counts 37).length; decide)]
    change Thread.transfer image _ _ _ ((Fn.__malloc_alloc_meta.b37 place___malloc_alloc_meta).eval _ v m) = _
    rw [Fn.__malloc_alloc_meta.b37_eval]
    rfl
  intro i hi _
  replace hi : i < 55 := hi
  iterate 55 (cases ‹Nat› <;> first | rfl | (exfalso; omega) | skip)

/-- Block 38: the growth answered? -/
theorem b38_step (v : Regs) (m : KernelData) (s : List (Frame KernelData)) :
    ∃ v', (blk 38 Fn.__malloc_alloc_meta.b38 v m s).blockStep image =
        .next (if word v 5 = word v 0 then blk 39 Fn.__malloc_alloc_meta.b39 v' m s
          else blk 26 Fn.__malloc_alloc_meta.b26 v' m s) ∧
      (∀ i (hi : i < Reg.count), i ≠ 19 → v'[i] = v[i]) := by
  rw [Thread.blockStep_enter func_am, Fn.__malloc_alloc_meta.b38_eval]
  simp only [X86Proofs.cmpSpec_ZF]
  by_cases h : word v 5 = word v 0
  · have hb : (Value.get 64 v[5] == Value.get 64 v[0]) = true := beq_iff_eq.mpr h
    simp only [eq_true h, hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, ?step, ?k⟩
    case step => am_jump
    case k => am_regs
  · have h' : ¬Value.get 64 v[5] = Value.get 64 v[0] := h
    have hb : (Value.get 64 v[5] == Value.get 64 v[0]) = false := beq_eq_false_iff_ne.mpr h'
    simp only [eq_false h, hb, Bool.not_false, ↓reduceIte]
    refine ⟨?_, ?step, ?k⟩
    case step => am_jump
    case k => am_regs

theorem pc151 : place___malloc_alloc_meta.pc Fn.__malloc_alloc_meta.code 151 = 0x406c9e := by
  decide +kernel

/-- Block 39: the guard, `__mmap(ctx.brk, 4096, PROT_NONE, MAP_ANON|MAP_PRIVATE|MAP_FIXED, -1, 0)`. -/
theorem b39_call (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (r : Readable m (ctxAddr + BitVec.ofNat 64 920) 8) (w : Writable image.code m (word v 4 - 8) 8) :
    ∃ u, (blk 39 Fn.__malloc_alloc_meta.b39 v m s).blockStep image = .ofOption
        (Thread.enterFn image "__mmap" u (memStore m (word v 4 - 8) (0x406c9e : BitVec 64))
          (.call "__malloc_alloc_meta" 40 (some ⟨64, 0x406c9e⟩) :: s)) ∧
      word u 1 = 50 ∧ word u 2 = 0 ∧ word u 4 = word v 4 - 8 ∧ word u 6 = 4096 ∧
      word u 7 = memLoad m (ctxAddr + BitVec.ofNat 64 920) 64 ∧ word u 8 = 4294967295 ∧ word u 9 = 0 ∧
      (∀ i (hi : i < Reg.count), i ≠ 1 → i ≠ 2 → i ≠ 4 → i ≠ 6 → i ≠ 7 → i ≠ 8 → i ≠ 9 →
        u[i] = v[i]) := by
  have w' : Writable image.code m (Value.get 64 v[4] - 8) 8 := w
  rw [Thread.blockStep_enter func_am, Fn.__malloc_alloc_meta.b39_eval]
  simp only [rip32, r, w', ↓reduceIte, pc151]
  refine ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?k⟩
  case k => am_regs

/-- Block 40: `ctx.brk = new`, the area at `new - 4096`. -/
theorem b40_step (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (w : Writable image.code m (ctxAddr + BitVec.ofNat 64 920) 8) :
    ∃ v', (blk 40 Fn.__malloc_alloc_meta.b40 v m s).blockStep image =
        .next (blk 31 Fn.__malloc_alloc_meta.b31 v'
          (memStore m (ctxAddr + BitVec.ofNat 64 920) (word v 5)) s) ∧
      word v' 5 = word v 5 - 4096 ∧ (∀ i (hi : i < Reg.count), i ≠ 5 → v'[i] = v[i]) := by
  rw [Thread.blockStep_enter func_am, Fn.__malloc_alloc_meta.b40_eval]
  simp only [rip34, w, ↓reduceIte]
  refine ⟨?_, ?step, ?a, ?k⟩
  case step => am_jump
  case a => rfl
  case k => am_regs

theorem pc155 : place___malloc_alloc_meta.pc Fn.__malloc_alloc_meta.code 155 = 0x406cb6 := by
  decide +kernel

/-- Block 41: `__errno_location()`. -/
theorem b41_call (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (w : Writable image.code m (word v 4 - 8) 8) :
    ∃ u, (blk 41 Fn.__malloc_alloc_meta.b41 v m s).blockStep image = .ofOption
        (Thread.enterFn image "__errno_location" u (memStore m (word v 4 - 8) (0x406cb6 : BitVec 64))
          (.call "__malloc_alloc_meta" 42 (some ⟨64, 0x406cb6⟩) :: s)) ∧
      word u 4 = word v 4 - 8 ∧ (∀ i (hi : i < Reg.count), i ≠ 4 → u[i] = v[i]) := by
  have w' : Writable image.code m (Value.get 64 v[4] - 8) 8 := w
  rw [Thread.blockStep_enter func_am, Fn.__malloc_alloc_meta.b41_eval]
  simp only [w', ↓reduceIte, pc155]
  refine ⟨_, rfl, rfl, ?k⟩
  case k => am_regs

/-- Block 42: `errno == ENOSYS`? -/
theorem b42_step (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (r : Readable m (word v 0) 4) :
    ∃ v', (blk 42 Fn.__malloc_alloc_meta.b42 v m s).blockStep image =
        .next (if memLoad m (word v 0) 32 = 38 then blk 20 Fn.__malloc_alloc_meta.b20 v' m s
          else blk 43 Fn.__malloc_alloc_meta.b43 v' m s) ∧
      (∀ i (hi : i < Reg.count), i ≠ 19 → v'[i] = v[i]) := by
  have r' : Readable m (Value.get 64 v[0]) 4 := r
  rw [Thread.blockStep_enter func_am, Fn.__malloc_alloc_meta.b42_eval]
  simp only [r', ↓reduceIte, X86Proofs.cmpSpec_ZF]
  by_cases h : memLoad m (word v 0) 32 = 38
  · have h' : memLoad m (Value.get 64 v[0]) 32 = 38 := h
    simp only [h, h', beq_self_eq_true, ↓reduceIte]
    refine ⟨?_, ?step, ?k⟩
    case step => am_jump
    case k => am_regs
  · have h' : ¬memLoad m (Value.get 64 v[0]) 32 = 38 := h
    have hb : (memLoad m (Value.get 64 v[0]) 32 == 38) = false := beq_eq_false_iff_ne.mpr h'
    simp only [h, hb, Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, ?step, ?k⟩
    case step => am_jump
    case k => am_regs

/-- Block 43: to the epilogue (return 0). -/
theorem b43_step (v : Regs) (m : KernelData) (s : List (Frame KernelData)) :
    ∃ v', (blk 43 Fn.__malloc_alloc_meta.b43 v m s).blockStep image =
        .next (blk 5 Fn.__malloc_alloc_meta.b5 v' m s) ∧ (∀ i (hi : i < Reg.count), v'[i] = v[i]) := by
  rw [Thread.blockStep_enter func_am, Fn.__malloc_alloc_meta.b43_eval]
  refine ⟨?_, ?step, ?k⟩
  case step => am_jump
  case k => am_regs

/-- Block 44: the first area, `meta_area_head = p`. -/
theorem b44_step (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (w : Writable image.code m (ctxAddr + BitVec.ofNat 64 56) 8) :
    ∃ v', (blk 44 Fn.__malloc_alloc_meta.b44 v m s).blockStep image =
        .next (blk 33 Fn.__malloc_alloc_meta.b33 v'
          (memStore m (ctxAddr + BitVec.ofNat 64 56) (word v 5)) s) ∧
      (∀ i (hi : i < Reg.count), v'[i] = v[i]) := by
  rw [Thread.blockStep_enter func_am, Fn.__malloc_alloc_meta.b44_eval]
  simp only [rip36, w, ↓reduceIte]
  refine ⟨?_, ?step, ?k⟩
  case step => am_jump
  case k => am_regs

/-- Block 45: `free_meta_head = m->next`. -/
theorem b45_step (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (r : Readable m (word v 3 + 8) 8) (w : Writable image.code m (ctxAddr + BitVec.ofNat 64 16) 8) :
    ∃ v', (blk 45 Fn.__malloc_alloc_meta.b45 v m s).blockStep image =
        .next (blk 4 Fn.__malloc_alloc_meta.b4 v'
          (memStore m (ctxAddr + BitVec.ofNat 64 16) (memLoad m (word v 3 + 8) 64)) s) ∧
      word v' 0 = memLoad m (word v 3 + 8) 64 ∧ (∀ i (hi : i < Reg.count), i ≠ 0 → v'[i] = v[i]) := by
  have r' : Readable m (Value.get 64 v[3] + 8) 8 := r
  rw [Thread.blockStep_enter func_am, Fn.__malloc_alloc_meta.b45_eval]
  simp only [rip37, r', w, ↓reduceIte]
  refine ⟨?_, ?step, ?a, ?k⟩
  case step => am_jump
  case a => rfl
  case k => am_regs

/-- Block 46: a one-element ring: `free_meta_head = 0`. -/
theorem b46_step (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (w : Writable image.code m (ctxAddr + BitVec.ofNat 64 16) 8) :
    ∃ v', (blk 46 Fn.__malloc_alloc_meta.b46 v m s).blockStep image =
        .next (blk 4 Fn.__malloc_alloc_meta.b4 v'
          (memStore m (ctxAddr + BitVec.ofNat 64 16) (0 : BitVec 64)) s) ∧
      (∀ i (hi : i < Reg.count), v'[i] = v[i]) := by
  rw [Thread.blockStep_enter func_am, Fn.__malloc_alloc_meta.b46_eval]
  simp only [rip38, w, ↓reduceIte]
  refine ⟨?_, ?step, ?k⟩
  case step => am_jump
  case k => am_regs

end ProvableZdr.Mallocng.AM
