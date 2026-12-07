import ProvableZdr.Mallocng.AllZero
import ProvableZdr.Mallocng.View
import ProvableZdr.Mallocng.MemOps
import X86Proofs.Refine.Lemma.Norm
import ProvableZdr.Llama2c.Img.Evals155
import ProvableZdr.Llama2c.Img.Evals156
import ProvableZdr.Llama2c.Img.Evals157
import ProvableZdr.Llama2c.Img.Evals158
import ProvableZdr.Llama2c.Img.Evals159
import ProvableZdr.Llama2c.Img.Evals160
import ProvableZdr.Llama2c.Img.Evals161
import ProvableZdr.Llama2c.Img.Evals162

/-!
# `nontrivial_free` (mallocng, `0x4064a0`, 228 instructions, 67 blocks, 5 `hlt`)

`nontrivial_free(g, i)` (`src/malloc/mallocng/free.c`) frees slot `i` of the group of meta `g`
when `free` cannot do it with one store: the group was full (`freed_mask == 0`), or this was its
last used slot. It either sets the slot's freed bit (`a_or`), re-queueing a full group on its
active ring first, or releases the whole group (`free_group`, recursing into the enclosing group
for a nested one) and returns the mapping to unmap.

**Contract (`ntfSpec`)**: from `HeapInv` with slot `i` in transit (bits clear, no `Slot`), the
call returns the `mapinfo` in RAX:RDX and a new abstract heap `H'` with `NtfRel H g i H' mi` and
`HeapMem E m' H'`, writing only the stack scratch and `H.footprint`.

This module proves the runs that keep the group (`mask + self ≠ all`); the release path follows.
-/

namespace ProvableZdr.Mallocng

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c

/-- The activation of `nontrivial_free(g, idx)`. -/
structure NtfCtx where
  call : Call
  E : HeapEnv
  H : HeapState
  g : Meta
  idx : Nat

/-- A mapped release finishes in the current frame. A nested release may ask
its parent to free a slot, with 32 bytes between successive entry pointers. -/
def ntfScratch (g : Meta) : Nat :=
  if g.maplen = 0 then 32 * (64 - g.sc) + 64 else 64

theorem ntfScratch_bounds (g : Meta) : 64 ≤ ntfScratch g ∧ ntfScratch g ≤ 32 * (64 - g.sc) + 64 := by
  unfold ntfScratch
  split <;> omega

def NtfCtx.stackLen (c : NtfCtx) : Nat := ntfScratch c.g

/-- The stack scratch, the return address included. -/
def NtfCtx.stack (c : NtfCtx) : Range :=
  (c.call.rsp - BitVec.ofNat 64 c.stackLen, c.stackLen + 8)

/-- **The precondition**: the heap invariant, `g` in use, slot `idx` in transit, and stack
scratch apart from the heap. -/
structure NtfPre (c : NtfCtx) (args : Regs) (m : KernelData) : Prop where
  holds : c.call.Holds args m
  inj : AllInjective m
  inv : HeapWF c.E c.H ∧ HeapMem c.E m c.H
  hg : c.g ∈ c.H.metas
  rdi : word args 7 = c.g.addr
  rsi : (word args 6).setWidth 32 = BitVec.ofNat 32 c.idx
  idxLe : c.idx ≤ c.g.lastIdx
  availClear : c.g.avail.getLsbD c.idx = false
  freedClear : c.g.freed.getLsbD c.idx = false
  transit : ∀ s ∈ c.H.slots, s.owner = c.g.addr → s.idx ≠ c.idx
  stackLow : c.stackLen ≤ c.call.rsp.toNat
  stackHigh : c.call.rsp.toNat + 8 ≤ Memory.userLimit
  stackRW : Readable m c.stack.1 c.stack.2 ∧ Writable c.E.code m c.stack.1 c.stack.2
  retOk : (memLoad m c.call.rsp 64).toNat < Memory.userLimit
  codeOk : c.E.code = image.code
  stackFields : ∀ f ∈ c.H.fields, NumDisjoint f.range c.stack
  stackCtx : NumDisjoint c.stack (ctxAddr, ctxSize)
  stackRegions : ∀ r ∈ c.H.regions, NumDisjoint r.range c.stack
  /-- The System V entry alignment: `rsp + 8` is 16-aligned (the release path spills XMM0 with
  `movaps`). -/
  rspAlign : c.call.rsp.toNat % 16 = 8

/-- **`nontrivial_free(g, idx)`** (RDI = `g`, ESI = `idx`). -/
def ntfSpec : FnSpec KernelData where
  Ctx := NtfCtx
  pre := NtfPre
  post c o := c.call.Returns o ∧ ∃ H' mi, NtfRel c.H c.g c.idx H' mi ∧ HeapMem c.E o.store H' ∧
    word o.values 0 = mi.1 ∧ word o.values 2 = mi.2 ∧
    KeptBytes c.call.mem o.store (c.stack :: c.H.footprint)

namespace Ntf

noncomputable abbrev atBlock (b : Nat) (body : Placement → Body KernelData)
    (v : Regs) (m : KernelData) : Thread KernelData :=
  ⟨"nontrivial_free", b, 0, ⟨v, body place_nontrivial_free, m⟩, []⟩

/-- RBP, R12–R15, FS base and MXCSR controls kept (RBX is saved on the stack), as 64-bit words:
what a callee's `Returns` gives. -/
def NKeep (v v' : Regs) : Prop :=
  word v' 5 = word v 5 ∧ word v' 12 = word v 12 ∧ word v' 13 = word v 13 ∧
    word v' 14 = word v 14 ∧ word v' 15 = word v 15 ∧ savedControls v' = savedControls v

theorem NKeep.trans {v₁ v₂ v₃ : Regs} (h₁ : NKeep v₁ v₂) (h₂ : NKeep v₂ v₃) :
    NKeep v₁ v₃ :=
  ⟨h₂.1.trans h₁.1, h₂.2.1.trans h₁.2.1, h₂.2.2.1.trans h₁.2.2.1, h₂.2.2.2.1.trans h₁.2.2.2.1,
    h₂.2.2.2.2.1.trans h₁.2.2.2.2.1, h₂.2.2.2.2.2.trans h₁.2.2.2.2.2⟩

/-! ## Bit helpers -/

theorem self_shift {x : BitVec 64} {idx : Nat} (h : x.setWidth 32 = BitVec.ofNat 32 idx)
    (hidx : idx < 32) :
    (1 : BitVec 32) <<< shiftCount 32 (BitVec.setWidth 8 (BitVec.setWidth 32 x)) = selfMask idx := by
  rw [h]
  have e : shiftCount 32 (BitVec.setWidth 8 (BitVec.ofNat 32 idx)) = idx := by
    unfold shiftCount
    simp only [show (32 : Nat) ≠ 64 by decide, ↓reduceIte, BitVec.toNat_setWidth,
      BitVec.toNat_ofNat]
    omega
  rw [e]; rfl

theorem last_shift (w : BitVec 64) :
    shiftCount 32 (BitVec.setWidth 8 (BitVec.setWidth 32 (w.setWidth 8) &&& 31)) = w.toNat % 32 := by
  unfold shiftCount
  simp only [show (32 : Nat) ≠ 64 by decide, ↓reduceIte, BitVec.toNat_setWidth]
  rw [GetMeta.lastIdx_bits]
  omega

theorem add_64_32 (a b : BitVec 32) :
    BitVec.setWidth 32 (BitVec.setWidth 64 a + BitVec.setWidth 64 b) = a + b := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add]
  have := a.isLt; have := b.isLt
  omega

/-! ## Block step lemmas: the runs that keep the group -/

theorem s16_64 (x : BitVec 16) : (x.setWidth 64).setWidth 16 = x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth]
  have := x.isLt
  omega

theorem s8_64_32 (x : BitVec 8) : (x.setWidth 64).setWidth 32 = x.setWidth 32 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth]
  have := x.isLt
  omega

theorem lastIdx64 (w : BitVec 64) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (w.setWidth 8) &&& 31) = BitVec.ofNat 64 (w.toNat % 32) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, GetMeta.lastIdx_bits, BitVec.toNat_ofNat]

/-- `b0`: push RBX, then load the meta's `mem` word, `freed_mask` and `avail_mask`. -/
theorem b0_step (v : Regs) (m : KernelData) {g : Meta} {idx : Nat}
    (h7 : Value.get 64 v[7] = g.addr) (h6 : (Value.get 64 v[6]).setWidth 32 = BitVec.ofNat 32 idx)
    (hidx : idx < 32) (hW : Writable image.code m (Value.get 64 v[4] - 8) 8)
    (hr8 : Readable (memStore m (Value.get 64 v[4] - 8) (Value.get 64 v[3])) (g.addr + 32) 8)
    (hr28 : Readable (memStore m (Value.get 64 v[4] - 8) (Value.get 64 v[3])) (g.addr + 28) 4)
    (hr24 : Readable (memStore m (Value.get 64 v[4] - 8) (Value.get 64 v[3])) (g.addr + 24) 4)
    (hl8 : memLoad (memStore m (Value.get 64 v[4] - 8) (Value.get 64 v[3])) (g.addr + 32) 8 =
      g.word.setWidth 8)
    (hl16 : memLoad (memStore m (Value.get 64 v[4] - 8) (Value.get 64 v[3])) (g.addr + 32) 16 =
      g.word.setWidth 16)
    (hfr : memLoad (memStore m (Value.get 64 v[4] - 8) (Value.get 64 v[3])) (g.addr + 28) 32 =
      g.freed)
    (hav : memLoad (memStore m (Value.get 64 v[4] - 8) (Value.get 64 v[3])) (g.addr + 24) 32 =
      g.avail) :
    ∃ v', (atBlock 0 Fn.nontrivial_free.b0 v m).blockStep image =
        .next (atBlock 1 Fn.nontrivial_free.b1 v'
          (memStore m (Value.get 64 v[4] - 8) (Value.get 64 v[3]))) ∧
      NKeep v v' ∧ Value.get 64 v'[3] = g.addr ∧ Value.get 64 v'[4] = Value.get 64 v[4] - 24 ∧
      Value.get 64 v'[0] = BitVec.setWidth 64 (g.word.setWidth 16) ∧
      Value.get 64 v'[1] = BitVec.setWidth 64 (BitVec.setWidth 32 (g.word.setWidth 8)) ∧
      Value.get 64 v'[2] = BitVec.setWidth 64 g.avail ∧
      Value.get 64 v'[6] = BitVec.setWidth 64 (selfMask idx) ∧
      Value.get 64 v'[7] = BitVec.setWidth 64 g.freed ∧
      Value.get 64 v'[8] = BitVec.setWidth 64 (g.word.setWidth 8) ∧
      Value.get 128 v'[23] = pairOf g.addr := by
  have hr1 := GetMeta.readable_le hr8 (show 1 ≤ 8 by decide)
  have hr2 := GetMeta.readable_le hr8 (show 2 ≤ 8 by decide)
  rw [Thread.blockStep_enter func_nontrivial_free, Fn.nontrivial_free.b0_eval]
  simp only [hW, h7, hr1, hr2, hr28, hr24, hl8, hl16, hfr, hav, ↓reduceIte, self_shift h6 hidx]
  refine ⟨?_, ?step, ?_⟩
  case step =>
    simp only [Thread.transfer_jump_local, Thread.enter_of_func func_nontrivial_free,
      Fn.nontrivial_free.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, BitVec.setWidth_eq _, BitVec.setWidth_eq _,
    BitVec.setWidth_eq _, BitVec.setWidth_eq _, BitVec.setWidth_eq _, BitVec.setWidth_eq _,
    BitVec.setWidth_eq _, BitVec.setWidth_eq _, BitVec.setWidth_eq _⟩

/-- `b1`: compare `self + (freed | avail)` with the all-slots mask. -/
theorem b1_step (v : Regs) (m : KernelData) {g : Meta} {idx : Nat}
    (h0 : Value.get 64 v[0] = BitVec.setWidth 64 (g.word.setWidth 16))
    (h1 : Value.get 64 v[1] = BitVec.setWidth 64 (BitVec.setWidth 32 (g.word.setWidth 8)))
    (h2 : Value.get 64 v[2] = BitVec.setWidth 64 g.avail)
    (h6 : Value.get 64 v[6] = BitVec.setWidth 64 (selfMask idx))
    (h7 : Value.get 64 v[7] = BitVec.setWidth 64 g.freed)
    (h8 : Value.get 64 v[8] = BitVec.setWidth 64 (g.word.setWidth 8)) :
    ∃ v', (atBlock 1 Fn.nontrivial_free.b1 v m).blockStep image =
        .next (if selfMask idx + (g.freed ||| g.avail) = allMask32 g
          then atBlock 14 Fn.nontrivial_free.b14 v' m
          else atBlock 2 Fn.nontrivial_free.b2 v' m) ∧
      NKeep v v' ∧ v'[3] = v[3] ∧ v'[4] = v[4] ∧ v'[6] = v[6] ∧ v'[8] = v[8] ∧ v'[23] = v[23] ∧
      Value.get 64 v'[0] = BitVec.ofNat 64 g.sc ∧
      Value.get 64 v'[7] = BitVec.setWidth 64 (g.freed ||| g.avail) ∧
      Value.get 64 v'[1] = BitVec.ofNat 64 g.lastIdx ∧
      Value.get 64 v'[10] = BitVec.ofNat 64 g.lastIdx := by
  rw [Thread.blockStep_enter func_nontrivial_free, Fn.nontrivial_free.b1_eval]
  simp only [h0, h1, h2, h6, h7, h8, setWidth_32, s16_64, s8_64_32, last_shift, add_64_32,
    cmpSpec_ZF, AllZero.sc_bits2]
  have hall : (2 : BitVec 32) <<< (g.word.toNat % 32) - 1 = allMask32 g := rfl
  simp only [hall]
  by_cases heq : selfMask idx + (g.freed ||| g.avail) = allMask32 g
  all_goals
    simp only [heq, beq_self_eq_true, ↓reduceIte, beq_eq_false_iff_ne.mpr, ne_eq, not_false_eq_true,
      Bool.false_eq_true]
    refine ⟨?_, ?step, ?_⟩
    case step =>
      simp only [Thread.transfer_jump_local, Thread.enter_of_func func_nontrivial_free,
        Fn.nontrivial_free.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
      rfl
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, BitVec.setWidth_eq _,
      BitVec.setWidth_eq _, (BitVec.setWidth_eq _).trans (lastIdx64 _),
      (BitVec.setWidth_eq _).trans (lastIdx64 _)⟩

/-- `b0` then `b1`: the entry, up to the test `self + (freed | avail) = all`. -/
theorem b01_step (v : Regs) (m : KernelData) {g : Meta} {idx : Nat}
    (h7 : Value.get 64 v[7] = g.addr) (h6 : (Value.get 64 v[6]).setWidth 32 = BitVec.ofNat 32 idx)
    (hidx : idx < 32) (hW : Writable image.code m (Value.get 64 v[4] - 8) 8)
    (hr8 : Readable (memStore m (Value.get 64 v[4] - 8) (Value.get 64 v[3])) (g.addr + 32) 8)
    (hr28 : Readable (memStore m (Value.get 64 v[4] - 8) (Value.get 64 v[3])) (g.addr + 28) 4)
    (hr24 : Readable (memStore m (Value.get 64 v[4] - 8) (Value.get 64 v[3])) (g.addr + 24) 4)
    (hl8 : memLoad (memStore m (Value.get 64 v[4] - 8) (Value.get 64 v[3])) (g.addr + 32) 8 =
      g.word.setWidth 8)
    (hl16 : memLoad (memStore m (Value.get 64 v[4] - 8) (Value.get 64 v[3])) (g.addr + 32) 16 =
      g.word.setWidth 16)
    (hfr : memLoad (memStore m (Value.get 64 v[4] - 8) (Value.get 64 v[3])) (g.addr + 28) 32 =
      g.freed)
    (hav : memLoad (memStore m (Value.get 64 v[4] - 8) (Value.get 64 v[3])) (g.addr + 24) 32 =
      g.avail) :
    ∃ v0 v', (atBlock 0 Fn.nontrivial_free.b0 v m).blockStep image =
        .next (atBlock 1 Fn.nontrivial_free.b1 v0
          (memStore m (Value.get 64 v[4] - 8) (Value.get 64 v[3]))) ∧
      (atBlock 1 Fn.nontrivial_free.b1 v0
          (memStore m (Value.get 64 v[4] - 8) (Value.get 64 v[3]))).blockStep image =
        .next (if selfMask idx + (g.freed ||| g.avail) = allMask32 g
          then atBlock 14 Fn.nontrivial_free.b14 v'
            (memStore m (Value.get 64 v[4] - 8) (Value.get 64 v[3]))
          else atBlock 2 Fn.nontrivial_free.b2 v'
            (memStore m (Value.get 64 v[4] - 8) (Value.get 64 v[3]))) ∧
      NKeep v v' ∧ Value.get 64 v'[3] = g.addr ∧ Value.get 64 v'[4] = Value.get 64 v[4] - 24 ∧
      Value.get 64 v'[0] = BitVec.ofNat 64 g.sc ∧
      Value.get 64 v'[6] = BitVec.setWidth 64 (selfMask idx) ∧
      Value.get 64 v'[7] = BitVec.setWidth 64 (g.freed ||| g.avail) ∧
      Value.get 64 v'[8] = BitVec.setWidth 64 (g.word.setWidth 8) ∧
      Value.get 128 v'[23] = pairOf g.addr ∧
      Value.get 64 v'[1] = BitVec.ofNat 64 g.lastIdx ∧
      Value.get 64 v'[10] = BitVec.ofNat 64 g.lastIdx := by
  obtain ⟨v0, s0, k0, e3, e4, e0, e1, e2, e6, e7, e8, e23⟩ :=
    b0_step v m h7 h6 hidx hW hr8 hr28 hr24 hl8 hl16 hfr hav
  obtain ⟨v', s1, k1, f3, f4, f6, f8, f23, f0, f7, f1, f10⟩ := b1_step v0 _ e0 e1 e2 e6 e7 e8
  exact ⟨v0, v', s0, s1, k0.trans k1, by rw [f3]; exact e3, by rw [f4]; exact e4, f0,
    by rw [f6]; exact e6, f7, by rw [f8]; exact e8, by rw [f23]; exact e23, f1, f10⟩

/-- Two block steps in a row (`b0` then `b1`). -/
theorem ExecWithin.step2 {img : Image KernelData} {F : Func KernelData} {f : Sym}
    {b b' : Nat} {cur cur' : CFG.Cursor (OpOn KernelData) Value KernelData Target Target.sig Reg.count}
    {stack stack' : List (Frame KernelData)} {u : Thread KernelData}
    {B N M : Nat} {o : CFG.Output Value KernelData Reg.count} (hF : img.func f = some F)
    (hN : (F.counts b).length ≤ N) (h1 : 1 ≤ N) (hM : (F.counts b').length ≤ M) (h1' : 1 ≤ M)
    (h : (⟨f, b, 0, cur, stack⟩ : Thread KernelData).blockStep img = .next ⟨f, b', 0, cur', stack'⟩)
    (h' : (⟨f, b', 0, cur', stack'⟩ : Thread KernelData).blockStep img = .next u)
    (hu : ExecWithin img B u o) : ExecWithin img (N + (M + B)) ⟨f, b, 0, cur, stack⟩ o :=
  ExecWithin.step hF hN h1 h (ExecWithin.step hF hM h1' h' hu)

theorem pc30 : place_nontrivial_free.pc Fn.nontrivial_free.code 30 + 7 +
    BitVec.signExtend 64 (place_nontrivial_free.rel32 Fn.nontrivial_free.code 0) = ctxAddr := by
  decide +kernel

theorem sext_sc {sc : Nat} (h : sc < 48) :
    BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 sc)) = BitVec.ofNat 64 sc := by
  rw [BitVec.signExtend_eq_setWidth_of_msb_false (by
    rw [BitVec.msb_eq_decide, GetMeta.small_32 (by omega)]; simp; omega)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, GetMeta.small_32 (by omega), BitVec.toNat_ofNat]

theorem activeAddr_b5 {sc : Nat} (_h : sc < 48) :
    ctxAddr + BitVec.ofNat 64 sc <<< 3 + 80 = activeAddr sc := by
  unfold activeAddr
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, ctxAddr_toNat,
    Nat.shiftLeft_eq, show (80 : BitVec 64).toNat = 80 from rfl]
  omega

theorem activeAddr_b10 {sc : Nat} (_h : sc < 48) :
    ctxAddr + (BitVec.ofNat 64 sc + 10) <<< 3 = activeAddr sc := by
  unfold activeAddr
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, ctxAddr_toNat,
    Nat.shiftLeft_eq, show (10 : BitVec 64).toNat = 10 from rfl]
  omega

theorem b2_step (v : Regs) (m : KernelData) {mask : BitVec 32}
    (h7 : Value.get 64 v[7] = BitVec.setWidth 64 mask) :
    ∃ v', (atBlock 2 Fn.nontrivial_free.b2 v m).blockStep image =
        .next (if mask ≠ 0 then atBlock 12 Fn.nontrivial_free.b12 v' m
          else atBlock 3 Fn.nontrivial_free.b3 v' m) ∧
      NKeep v v' ∧ v'[0] = v[0] ∧ v'[3] = v[3] ∧ v'[4] = v[4] ∧ v'[6] = v[6] ∧ v'[23] = v[23] := by
  have hm32 : BitVec.setWidth 32 (BitVec.setWidth 64 mask) = mask := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth]; have := mask.isLt; omega
  have hz : ((!(testFlags (BitVec.setWidth 32 (Value.get 64 v[7]) &&&
      BitVec.setWidth 32 (Value.get 64 v[7]))).ZF.getD false) = true) = (mask ≠ 0) := by
    change ((!((BitVec.setWidth 32 (Value.get 64 v[7]) &&& BitVec.setWidth 32 (Value.get 64 v[7]))
      == 0)) = true) = _
    rw [h7, BitVec.and_self, hm32]
    simp
  rw [Thread.blockStep_enter func_nontrivial_free, Fn.nontrivial_free.b2_eval]
  simp only [hz]
  by_cases hm : mask ≠ 0
  all_goals
    simp only [hm, ↓reduceIte, ne_eq, not_false_eq_true]
    refine ⟨?_, ?step, ?_⟩
    case step =>
      simp only [Thread.transfer_jump_local, Thread.enter_of_func func_nontrivial_free,
        Fn.nontrivial_free.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
      rfl
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩

theorem b3_step (v : Regs) (m : KernelData) {sc : Nat}
    (h0 : Value.get 64 v[0] = BitVec.ofNat 64 sc) (hsc : sc < 48) :
    ∃ v', (atBlock 3 Fn.nontrivial_free.b3 v m).blockStep image =
        .next (atBlock 5 Fn.nontrivial_free.b5 v' m) ∧
      NKeep v v' ∧ v'[0] = v[0] ∧ v'[3] = v[3] ∧ v'[4] = v[4] ∧ v'[6] = v[6] ∧ v'[23] = v[23] := by
  rw [Thread.blockStep_enter func_nontrivial_free, Fn.nontrivial_free.b3_eval]
  rw [h0, GetMeta.jle_small (by rw [GetMeta.small_32 (by omega)]; omega) (by decide),
    GetMeta.small_32 (show sc < 2 ^ 31 by omega)]
  simp only [show sc ≤ (47 : BitVec 32).toNat by change sc ≤ 47; omega, decide_true, ↓reduceIte]
  refine ⟨?_, ?step, ?_⟩
  case step =>
    simp only [Thread.transfer_jump_local, Thread.enter_of_func func_nontrivial_free,
      Fn.nontrivial_free.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩

theorem b5_step (v : Regs) (m : KernelData) {sc : Nat} {ga act : BitVec 64}
    (h0 : Value.get 64 v[0] = BitVec.ofNat 64 sc) (h3 : Value.get 64 v[3] = ga) (hsc : sc < 48)
    (hr : Readable m (activeAddr sc) 8) (hl : memLoad m (activeAddr sc) 64 = act) :
    ∃ v', (atBlock 5 Fn.nontrivial_free.b5 v m).blockStep image =
        .next (if act = ga then atBlock 12 Fn.nontrivial_free.b12 v' m
          else atBlock 6 Fn.nontrivial_free.b6 v' m) ∧
      NKeep v v' ∧ v'[3] = v[3] ∧ v'[4] = v[4] ∧ v'[6] = v[6] ∧ v'[23] = v[23] ∧
      Value.get 64 v'[8] = ctxAddr ∧ Value.get 64 v'[2] = BitVec.ofNat 64 sc := by
  rw [Thread.blockStep_enter func_nontrivial_free, Fn.nontrivial_free.b5_eval]
  simp only [h0, h3, pc30, sext_sc hsc, activeAddr_b5 hsc, hr, hl, cmpSpec_ZF, ↓reduceIte]
  by_cases he : act = ga
  all_goals
    simp only [he, beq_self_eq_true, beq_eq_false_iff_ne.mpr, ne_eq, not_false_eq_true,
      ↓reduceIte, Bool.false_eq_true]
    refine ⟨?_, ?step, ?_⟩
    case step =>
      simp only [Thread.transfer_jump_local, Thread.enter_of_func func_nontrivial_free,
        Fn.nontrivial_free.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
      rfl
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, BitVec.setWidth_eq _,
      BitVec.setWidth_eq _⟩

theorem b6_step (v : Regs) (m : KernelData) {ga : BitVec 64}
    (h3 : Value.get 64 v[3] = ga) (hr : Readable m (ga + 8) 8) (hl : memLoad m (ga + 8) 64 = 0) :
    ∃ v', (atBlock 6 Fn.nontrivial_free.b6 v m).blockStep image =
        .next (atBlock 8 Fn.nontrivial_free.b8 v' m) ∧
      NKeep v v' ∧ v'[2] = v[2] ∧ v'[3] = v[3] ∧ v'[4] = v[4] ∧ v'[6] = v[6] ∧ v'[8] = v[8] ∧
      v'[23] = v[23] := by
  rw [Thread.blockStep_enter func_nontrivial_free, Fn.nontrivial_free.b6_eval]
  simp only [h3, hr, hl, cmpSpec_ZF, beq_self_eq_true, ↓reduceIte]
  refine ⟨?_, ?step, ?_⟩
  case step =>
    simp only [Thread.transfer_jump_local, Thread.enter_of_func func_nontrivial_free,
      Fn.nontrivial_free.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem b8_step (v : Regs) (m : KernelData) {ga : BitVec 64}
    (h3 : Value.get 64 v[3] = ga) (hr : Readable m ga 8) (hl : memLoad m ga 64 = 0) :
    ∃ v', (atBlock 8 Fn.nontrivial_free.b8 v m).blockStep image =
        .next (atBlock 10 Fn.nontrivial_free.b10 v' m) ∧
      NKeep v v' ∧ v'[2] = v[2] ∧ v'[3] = v[3] ∧ v'[4] = v[4] ∧ v'[6] = v[6] ∧ v'[8] = v[8] ∧
      v'[23] = v[23] := by
  rw [Thread.blockStep_enter func_nontrivial_free, Fn.nontrivial_free.b8_eval]
  simp only [h3, hr, hl, cmpSpec_ZF, beq_self_eq_true, ↓reduceIte]
  refine ⟨?_, ?step, ?_⟩
  case step =>
    simp only [Thread.transfer_jump_local, Thread.enter_of_func func_nontrivial_free,
      Fn.nontrivial_free.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem b10_step (v : Regs) (m : KernelData) {sc : Nat} {hd : BitVec 64}
    (h8 : Value.get 64 v[8] = ctxAddr) (h2 : Value.get 64 v[2] = BitVec.ofNat 64 sc) (hsc : sc < 48)
    (hr : Readable m (activeAddr sc) 8) (hl : memLoad m (activeAddr sc) 64 = hd) :
    ∃ v', (atBlock 10 Fn.nontrivial_free.b10 v m).blockStep image =
        .next (if hd = 0 then atBlock 67 Fn.nontrivial_free.b67 v' m
          else atBlock 11 Fn.nontrivial_free.b11 v' m) ∧
      NKeep v v' ∧ v'[3] = v[3] ∧ v'[4] = v[4] ∧ v'[6] = v[6] ∧ v'[8] = v[8] ∧ v'[23] = v[23] ∧
      Value.get 64 v'[0] = hd ∧ Value.get 64 v'[2] = BitVec.ofNat 64 sc + 10 := by
  rw [Thread.blockStep_enter func_nontrivial_free, Fn.nontrivial_free.b10_eval]
  simp only [h8, h2, activeAddr_b10 hsc, hr, hl, BitVec.and_self]
  have hz : (testFlags hd).ZF.getD false = decide (hd = 0) := by
    change (hd == 0) = _; rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
  simp only [hz]
  by_cases he : hd = 0
  all_goals
    simp only [he, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true]
    refine ⟨?_, ?step, ?_⟩
    case step =>
      simp only [Thread.transfer_jump_local, Thread.enter_of_func func_nontrivial_free,
        Fn.nontrivial_free.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
      rfl
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, BitVec.setWidth_eq _, BitVec.setWidth_eq _⟩

theorem b11_step (v : Regs) (m : KernelData) {ga hd tl : BitVec 64}
    (h3 : Value.get 64 v[3] = ga) (h0 : Value.get 64 v[0] = hd)
    (hw1 : Writable image.code m (ga + 8) 8)
    (hr1 : Readable (memStore m (ga + 8) hd) hd 8)
    (htl : memLoad (memStore m (ga + 8) hd) hd 64 = tl)
    (hw2 : Writable image.code (memStore m (ga + 8) hd) ga 8)
    (hw3 : Writable image.code (memStore (memStore m (ga + 8) hd) ga tl) (tl + 8) 8)
    (hr3 : Readable (memStore (memStore (memStore m (ga + 8) hd) ga tl) (tl + 8) ga) (ga + 8) 8)
    (hhd : memLoad (memStore (memStore (memStore m (ga + 8) hd) ga tl) (tl + 8) ga) (ga + 8) 64 =
      hd)
    (hw4 : Writable image.code
      (memStore (memStore (memStore m (ga + 8) hd) ga tl) (tl + 8) ga) hd 8) :
    ∃ v', (atBlock 11 Fn.nontrivial_free.b11 v m).blockStep image =
        .next (atBlock 12 Fn.nontrivial_free.b12 v'
          (memStore (memStore (memStore (memStore m (ga + 8) hd) ga tl) (tl + 8) ga) hd ga)) ∧
      NKeep v v' ∧ v'[3] = v[3] ∧ v'[4] = v[4] ∧ v'[6] = v[6] := by
  rw [Thread.blockStep_enter func_nontrivial_free, Fn.nontrivial_free.b11_eval]
  simp only [h3, h0, hw1, hr1, htl, hw2, hw3, hr3, hhd, hw4, ↓reduceIte]
  refine ⟨?_, ?step, ?_⟩
  case step =>
    simp only [Thread.transfer_jump_local, Thread.enter_of_func func_nontrivial_free,
      Fn.nontrivial_free.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

theorem b67_step (v : Regs) (m : KernelData) {sc : Nat} {ga : BitVec 64}
    (h3 : Value.get 64 v[3] = ga) (h8 : Value.get 64 v[8] = ctxAddr)
    (h2 : Value.get 64 v[2] = BitVec.ofNat 64 sc + 10) (hsc : sc < 48)
    (hw1 : Writable image.code m ga 16)
    (hw2 : Writable image.code (memStore m ga (Value.get 128 v[23])) (activeAddr sc) 8) :
    ∃ v', (atBlock 67 Fn.nontrivial_free.b67 v m).blockStep image =
        .next (atBlock 12 Fn.nontrivial_free.b12 v'
          (memStore (memStore m ga (Value.get 128 v[23])) (activeAddr sc) ga)) ∧
      NKeep v v' ∧ v'[3] = v[3] ∧ v'[4] = v[4] ∧ v'[6] = v[6] := by
  rw [Thread.blockStep_enter func_nontrivial_free, Fn.nontrivial_free.b67_eval]
  simp only [h3, h8, h2, activeAddr_b10 hsc, hw1, hw2, ↓reduceIte]
  refine ⟨?_, ?step, ?_⟩
  case step =>
    simp only [Thread.transfer_jump_local, Thread.enter_of_func func_nontrivial_free,
      Fn.nontrivial_free.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

theorem b12_step (v : Regs) (m : KernelData) {ga : BitVec 64} {idx : Nat}
    (h3 : Value.get 64 v[3] = ga) (h6 : Value.get 64 v[6] = BitVec.setWidth 64 (selfMask idx))
    (hw : Writable image.code m (ga + 28) 4) (hl : InLine (ga + 28) 4) :
    ∃ v', (atBlock 12 Fn.nontrivial_free.b12 v m).blockStep image =
        .next (atBlock 13 Fn.nontrivial_free.b13 v'
          (memStore m (ga + 28) (memLoad m (ga + 28) 32 ||| selfMask idx))) ∧
      NKeep v v' ∧ v'[4] = v[4] ∧ Value.get 64 v'[0] = 0 ∧ Value.get 64 v'[2] = 0 := by
  have hs : BitVec.setWidth 32 (BitVec.setWidth 64 (selfMask idx)) = selfMask idx := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth]
    have := (selfMask idx).isLt; omega
  rw [Thread.blockStep_enter func_nontrivial_free, Fn.nontrivial_free.b12_eval]
  simp only [h3, h6, hs, hw, hl, and_self, ↓reduceIte]
  refine ⟨?_, ?step, ?_⟩
  case step =>
    simp only [Thread.transfer_jump_local, Thread.enter_of_func func_nontrivial_free,
      Fn.nontrivial_free.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

theorem b13_step (v : Regs) (m : KernelData)
    (hr : Readable m (Value.get 64 v[4] + 16) 8) (hr2 : Readable m (Value.get 64 v[4] + 24) 8)
    (hlt : (memLoad m (Value.get 64 v[4] + 24) 64).toNat < Memory.userLimit) :
    ∃ o : CFG.Output Value KernelData Reg.count,
      (atBlock 13 Fn.nontrivial_free.b13 v m).blockStep image = .done o ∧
      o.store = m ∧ o.tag = some ⟨64, memLoad m (Value.get 64 v[4] + 24) 64⟩ ∧
      Value.get 64 o.values[4] = Value.get 64 v[4] + 32 ∧
      Value.get 64 o.values[3] = memLoad m (Value.get 64 v[4] + 16) 64 ∧
      o.values[0] = v[0] ∧ o.values[2] = v[2] ∧ NKeep v o.values := by
  rw [Thread.blockStep_enter func_nontrivial_free, Fn.nontrivial_free.b13_eval]
  simp only [hr, hr2, hlt, and_self, ↓reduceIte]
  refine ⟨?_, ?step, ?_⟩
  case step =>
    simp only [Thread.transfer_returned, Thread.ret_nil]
    rfl
  exact ⟨rfl, rfl, BitVec.setWidth_eq _, BitVec.setWidth_eq _, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-! ## The entry state -/

/-- What the entry gives every run: the invariant split, the stack arithmetic, and the push of
RBX. -/
structure Entry (c : NtfCtx) (args : Regs) (m : KernelData) : Prop where
  wf : HeapWF c.E c.H
  mem : HeapMem c.E m c.H
  rsp8 : (c.call.rsp - 8).toNat = c.call.rsp.toNat - 8
  stk : c.stack.1.toNat = c.call.rsp.toNat - c.stackLen
  len : 64 ≤ c.stackLen

theorem Entry.of {c : NtfCtx} {args : Regs} {m : KernelData} (hp : NtfPre c args m) :
    Entry c args m := by
  have hlen : 64 ≤ c.stackLen := (ntfScratch_bounds c.g).1
  have hlo := hp.stackLow
  exact ⟨hp.inv.1, hp.inv.2, rsp_sub_toNat (k := 8) (by omega),
    rsp_sub_toNat (a := c.call.rsp) (k := c.stackLen) hlo, hlen⟩

/-- A range of the stack scratch, given by its offset below RSP. -/
theorem stack_within {c : NtfCtx} {args : Regs} {m : KernelData} (_hp : NtfPre c args m)
    (he : Entry c args m) {a : BitVec 64} {n : Nat} (h1 : c.call.rsp.toNat - c.stackLen ≤ a.toNat)
    (h2 : a.toNat + n ≤ c.call.rsp.toNat + 8) : Within (a, n) c.stack := by
  have hs : (c.call.rsp - BitVec.ofNat 64 c.stackLen).toNat = c.call.rsp.toNat - c.stackLen :=
    he.stk
  simp only [Within, NtfCtx.stack, hs]; constructor <;> omega

theorem stack_apart_fields {c : NtfCtx} {args : Regs} {m : KernelData}
    (hp : NtfPre c args m) {w : Range} (hw : Within w c.stack) :
    ∀ f ∈ c.H.fields, NumDisjoint f.range w := fun f hf =>
  NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ hw (hp.stackFields f hf)

/-- The push of RBX keeps the heap in memory. -/
theorem push_mem {c : NtfCtx} {args : Regs} {m : KernelData} (hp : NtfPre c args m)
    (he : Entry c args m) (v : BitVec 64) :
    HeapMem c.E (memStore m (c.call.rsp - 8) v) c.H ∧
      KeptBytes m (memStore m (c.call.rsp - 8) v) [(c.call.rsp - 8, 64 / 8)] ∧
      AllInjective (memStore m (c.call.rsp - 8) v) := by
  have hk := KeptBytes.store m (c.call.rsp - 8) v
  have hw : Within (c.call.rsp - 8, 64 / 8) c.stack :=
    stack_within hp he (by rw [he.rsp8]; have := he.len; omega) (by rw [he.rsp8]; omega)
  refine ⟨he.mem.frame hp.inj hk fun w hw' => ?_, hk, hp.inj.of_space hk.space⟩
  rw [List.mem_singleton] at hw'; subst hw'
  refine ⟨by simp only; rw [he.rsp8]; have := hp.stackHigh; omega, stack_apart_fields hp hw⟩

/-- Writing a meta's `freed_mask`: writable, and in one cache line. -/
theorem freed_ok {E : HeapEnv} {H : HeapState} {m : KernelData} (hwf : HeapLayout E H)
    (hmem : HeapMem E m H) {g : Meta} (hg : g ∈ H.metas) :
    Writable E.code m (g.addr + 28) 4 ∧ InLine (g.addr + 28) 4 := by
  have hga : g.addr ∈ H.metaAddrs ++ H.freeAddrs := List.mem_append_left _ (List.mem_map_of_mem hg)
  have hlow := hwf.struct_low hga
  obtain ⟨-, hwr⟩ := HeapInv.struct_writable hwf hmem hga
  have e28 : (g.addr + 28).toNat = g.addr.toNat + 28 :=
    toNat_add_small (c := 28) (by unfold Memory.userLimit metaBytes at *; omega)
  refine ⟨hwr.sub (by omega) (by rw [e28]; unfold metaBytes; omega), ?_⟩
  obtain ⟨A, -, k, hk, hgA, hAal, -, -, -⟩ := hwf.issued_within hga
  have := (metaSlot_masks_inLine hAal hk).2
  rw [← hgA] at this
  exact this

theorem rsp_arith (r : BitVec 64) : r - 24 + 16 = r - 8 ∧ r - 24 + 24 = r ∧ r - 24 + 32 = r + 8 := by
  refine ⟨?_, ?_, ?_⟩ <;> bv_omega

/-- The stack bytes at `rsp - 8` (saved RBX) and `rsp` (return address) are apart from every
heap field. -/
theorem slots_within {c : NtfCtx} {args : Regs} {m : KernelData} (hp : NtfPre c args m)
    (he : Entry c args m) :
    Within (c.call.rsp - 8, 8) c.stack ∧ Within (c.call.rsp, 8) c.stack := by
  constructor
  · exact stack_within hp he (by rw [he.rsp8]; have := he.len; omega) (by rw [he.rsp8]; omega)
  · exact stack_within hp he (by have := he.len; omega) (by omega)

/-- **The end of every run that keeps the group**: `a_or` (b11), then pop and return (b12). -/
theorem finish {c : NtfCtx} {args : Regs} {m : KernelData} (hp : NtfPre c args m)
    (he : Entry c args m) {HB : HeapState} {mB : KernelData} (hlB : HeapLayout c.E HB)
    (hmemB : HeapMem c.E mB HB) {gB : Meta} (hgB : gB ∈ HB.metas) (hgBa : gB.addr = c.g.addr)
    (hinjB : AllInjective mB) (hkB : KeptBytes m mB (c.stack :: c.H.footprint))
    (hpush : memLoad mB (c.call.rsp - 8) 64 = word args 3)
    (hret : memLoad mB c.call.rsp 64 = c.call.ret)
    {v : Regs} (hk : NKeep args v) (h3 : Value.get 64 v[3] = c.g.addr)
    (h4 : Value.get 64 v[4] = c.call.rsp - 24)
    (h6 : Value.get 64 v[6] = BitVec.setWidth 64 (selfMask c.idx))
    (hfrB : memLoad mB (c.g.addr + 28) 32 = gB.freed) :
    ∃ o, ExecWithin image 8 (atBlock 12 Fn.nontrivial_free.b12 v mB) o ∧
      c.call.Returns o ∧ HeapMem c.E o.store (HB.updMetas (orMeta gB c.idx)) ∧
      word o.values 0 = 0 ∧ word o.values 2 = 0 ∧
      KeptBytes m o.store (c.stack :: c.H.footprint) := by
  obtain ⟨hargs, hm⟩ := hp.holds
  subst hargs hm
  obtain ⟨hw28, hl28⟩ := freed_ok hlB hmemB hgB
  rw [hgBa] at hw28 hl28
  obtain ⟨v', s11, k11, e4, h0', h2'⟩ := b12_step v mB h3 h6 (hp.codeOk ▸ hw28) hl28
  rw [hfrB] at s11
  obtain ⟨wpush, wret⟩ := slots_within hp he
  have hga : c.g.addr ∈ c.H.metaAddrs ++ c.H.freeAddrs :=
    List.mem_append_left _ (List.mem_map_of_mem hp.hg)
  have hlowg := he.wf.layout.struct_low hga
  have e28 : (c.g.addr + 28).toNat = c.g.addr.toNat + 28 :=
    toNat_add_small (c := 28) (by unfold Memory.userLimit metaBytes at *; omega)
  -- the freed field of `g` in `H` is apart from the stack
  have hfrField : (⟨c.g.addr + 0x1c, 4, c.g.freed.setWidth 64⟩ : Field) ∈ c.H.fields :=
    HeapState.mem_fields_meta hp.hg (by simp [HeapState.metaFieldsOf])
  have hapS := hp.stackFields _ hfrField
  have hap_push : NumDisjoint (c.call.rsp - 8, 64 / 8) (c.g.addr + 28, 32 / 8) :=
    (NumDisjoint.within (show Within _ c.stack from wpush) ⟨Nat.le_refl _, Nat.le_refl _⟩
      hapS.symm)
  have hap_ret : NumDisjoint (c.call.rsp, 64 / 8) (c.g.addr + 28, 32 / 8) :=
    (NumDisjoint.within (show Within _ c.stack from wret) ⟨Nat.le_refl _, Nat.le_refl _⟩
      hapS.symm)
  have hsp := hkB.space
  have hlow28 : (c.g.addr + 28).toNat + 32 / 8 ≤ Memory.userLimit := by
    rw [e28]; unfold metaBytes at hlowg; omega
  have hpush8 : (c.call.rsp - 8).toNat + 64 / 8 ≤ Memory.userLimit := by
    rw [he.rsp8]; have := hp.stackHigh; omega
  have hret8 : c.call.rsp.toNat + 64 / 8 ≤ Memory.userLimit := by have := hp.stackHigh; omega
  have lpush : memLoad (memStore mB (c.g.addr + 28) (gB.freed ||| selfMask c.idx)) (c.call.rsp - 8) 64 = word c.call.args 3 := by
    rw [load_store_apart hinjB rfl hpush8 hlow28 hap_push, hpush]
  have lret : memLoad (memStore mB (c.g.addr + 28) (gB.freed ||| selfMask c.idx)) c.call.rsp 64 = c.call.ret := by
    rw [load_store_apart hinjB rfl hret8 hlow28 hap_ret, hret]
  have rS : Readable c.call.mem c.stack.1 c.stack.2 := hp.stackRW.1
  have rpush : Readable (memStore mB (c.g.addr + 28) (gB.freed ||| selfMask c.idx)) (c.call.rsp - 8) 8 :=
    Readable.memStore (hkB.readable (rS.sub wpush.1 wpush.2)) _ _
  have rret : Readable (memStore mB (c.g.addr + 28) (gB.freed ||| selfMask c.idx)) c.call.rsp 8 :=
    Readable.memStore (hkB.readable (rS.sub wret.1 wret.2)) _ _
  obtain ⟨ar1, ar2, ar3⟩ := rsp_arith c.call.rsp
  have h4' : Value.get 64 v'[4] = c.call.rsp - 24 := by rw [e4]; exact h4
  obtain ⟨o, s12, hst, htag, ho4, ho3, ho0, ho2, k12⟩ := b13_step v' (memStore mB (c.g.addr + 28) (gB.freed ||| selfMask c.idx))
    (by rw [h4', ar1]; exact rpush) (by rw [h4', ar2]; exact rret)
    (by rw [h4', ar2, lret]; exact hp.retOk)
  refine ⟨o, (ExecWithin.step func_nontrivial_free (N := 3) (by decide) (by decide) s11
    (ExecWithin.doneAt func_nontrivial_free (n := 3) s12 (by decide))).mono (by omega), ⟨?_, ?_, ?_⟩,
    ?_, ?_, ?_, ?_⟩
  · rw [htag, h4', ar2, lret]
  · show Value.get 64 o.values[4] = Value.get 64 c.call.args[4] + 8
    rw [ho4, h4', ar3]; rfl
  · obtain ⟨k5, k12', k13, k14, k15, k53⟩ := (hk.trans k11).trans k12
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show Value.get 64 o.values[3] = Value.get 64 c.call.args[3]
      rw [ho3, h4', ar1, lpush]; rfl
    · exact k5
    · exact k12'
    · exact k13
    · exact k14
    · exact k15
    · exact k53
  · rw [hst, ← hgBa]; exact HeapMem.orMeta hlB hmemB hinjB hgB c.idx
  · show Value.get 64 o.values[0] = 0; rw [ho0]; exact h0'
  · show Value.get 64 o.values[2] = 0; rw [ho2]; exact h2'
  · rw [hst]
    refine hkB.absorb (KeptBytes.store mB _ _) fun w' hw' => ?_
    rw [List.mem_singleton] at hw'; subst hw'
    refine ⟨(c.g.addr, metaBytes), ?_, by simp only; omega, by simp only; rw [e28]; unfold metaBytes; omega,
      hlowg⟩
    unfold HeapState.footprint
    exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨_, hga, rfl⟩)))

/-- The push of RBX and what it leaves: the pushed value and return address readable back,
every field of `g` at the widths `b0` loads. -/
theorem after_push {c : NtfCtx} {args : Regs} {m : KernelData} (hp : NtfPre c args m)
    (he : Entry c args m) :
    let m1 := memStore m (c.call.rsp - 8) (word args 3)
    HeapMem c.E m1 c.H ∧ AllInjective m1 ∧ KeptBytes m m1 (c.stack :: c.H.footprint) ∧
      MetaFacts m1 c.g ∧ memLoad m1 (c.call.rsp - 8) 64 = word args 3 ∧
      memLoad m1 c.call.rsp 64 = memLoad m c.call.rsp 64 ∧
      Writable image.code m (c.call.rsp - 8) 8 := by
  intro m1
  obtain ⟨hmem1, hk1, hinj1⟩ := push_mem hp he (word args 3)
  obtain ⟨wpush, wret⟩ := slots_within hp he
  have hW : Writable c.E.code m (c.call.rsp - 8) 8 := hp.stackRW.2.sub wpush.1 wpush.2
  rw [hp.codeOk] at hW
  have hpush8 : (c.call.rsp - 8).toNat + 64 / 8 ≤ Memory.userLimit := by
    rw [he.rsp8]; have := hp.stackHigh; omega
  have hret8 : c.call.rsp.toNat + 64 / 8 ≤ Memory.userLimit := by have := hp.stackHigh; omega
  have hd : NumDisjoint (c.call.rsp, 64 / 8) (c.call.rsp - 8, 64 / 8) := by
    unfold NumDisjoint; simp only; rw [he.rsp8]; have := he.len; have := hp.stackLow; omega
  refine ⟨hmem1, hinj1, ?_, MetaFacts.of_fields fun f hf =>
    hmem1.fields f (HeapState.mem_fields_meta hp.hg hf), ?_, ?_, hW⟩
  · refine (KeptBytes.refl m _).absorb hk1 fun w hw => ?_
    rw [List.mem_singleton] at hw; subst hw
    exact ⟨c.stack, List.mem_cons_self, wpush.1, wpush.2, by
      have h1 := hp.stackHigh; have h2 := he.stk; have h3 := hp.stackLow
      simp only [NtfCtx.stack] at h2 ⊢; omega⟩
  · exact memLoad_memStore_kernel image.code m _ (by decide) (by decide) _ hW
  · exact load_store_apart hp.inj rfl hret8 hpush8 hd

/-- `mask = 0` and `mask + self ≠ all` force a class below 48 (class 63 has one slot). -/
theorem sc_of_keep {c : NtfCtx} {args : Regs} {m : KernelData} (hp : NtfPre c args m)
    (hne : selfMask c.idx + (c.g.freed ||| c.g.avail) ≠ allMask32 c.g)
    (hz : c.g.freed ||| c.g.avail = 0) : c.g.sc < 48 := by
  obtain ⟨-, hsc, -, -, h63⟩ := hp.inv.1.metaOk c.g hp.hg
  rcases hsc with h | h
  · exact h
  · obtain ⟨hl, -⟩ := h63 h
    have hi : c.idx = 0 := by have := hp.idxLe; omega
    exfalso; apply hne
    rw [hz, hi]; unfold allMask32; rw [hl]; decide

set_option maxHeartbeats 400000 in
/-- **The runs that only set the slot's freed bit** (`NtfRel.orOnly`). -/
theorem or_run {c : NtfCtx} {args : Regs} {m : KernelData} (hp : NtfPre c args m)
    (hne : selfMask c.idx + (c.g.freed ||| c.g.avail) ≠ allMask32 c.g)
    (hcase : c.g.freed ||| c.g.avail ≠ 0 ∨
      (c.g.freed ||| c.g.avail = 0 ∧ c.H.active c.g.sc = c.g.addr)) :
    ∃ o, ExecWithin image 64 (atBlock 0 Fn.nontrivial_free.b0 args m) o ∧ ntfSpec.post c o := by
  have capacity := retainStride_of_nonlast (hp.inv.1.metaOk _ hp.hg).2.2.2.1
    hp.idxLe hp.availClear hp.freedClear hne
  obtain ⟨hargs, hm⟩ := hp.holds
  subst hargs hm
  have he := Entry.of hp
  obtain ⟨hmem1, hinj1, hk1, hF1, lpush, lret, hW⟩ := after_push hp he
  have hidx : c.idx < 32 := by
    have := hp.idxLe; have := (hp.inv.1.metaOk c.g hp.hg).1; omega
  obtain ⟨v0, v1, s0, s0b, k1, h3_1, h4_1, h0_1, h6_1, h7_1, -, -, -, -⟩ := b01_step c.call.args c.call.mem (g := c.g) hp.rdi hp.rsi
    hidx hW hF1.word.1 hF1.freed.1 hF1.avail.1 hF1.word8 hF1.word16 hF1.freed.2 hF1.avail.2
  rw [ite_eq_right hne] at s0b
  obtain ⟨v2, s1, k2, e0_2, e3_2, e4_2, e6_2, -⟩ := b2_step v1 _ h7_1
  have fin := fun {v : Regs} (hk : NKeep c.call.args v) (h3 : Value.get 64 v[3] = c.g.addr)
      (h4 : Value.get 64 v[4] = c.call.rsp - 24)
      (h6 : Value.get 64 v[6] = BitVec.setWidth 64 (selfMask c.idx)) =>
    finish hp he he.wf.layout hmem1 hp.hg rfl hinj1 hk1 lpush lret hk h3 h4 h6
      hF1.freed.2
  rcases hcase with hnz | ⟨hz, hact⟩
  · rw [ite_eq_left hnz] at s1
    obtain ⟨o, hex, hret, hmem, h0, h2, hk⟩ := fin (k1.trans k2) (by rw [e3_2]; exact h3_1)
      (by rw [e4_2]; exact h4_1) (by rw [e6_2]; exact h6_1)
    refine ⟨o, (ExecWithin.step2 func_nontrivial_free (N := 13) (M := 12) (by decide) (by decide) (by decide)
      (by decide) s0 s0b
      (ExecWithin.step func_nontrivial_free (N := 2) (by decide) (by decide) s1 hex)).mono
      (by omega), hret, _, (0, 0), NtfRel.orOnly (Or.inl hnz) capacity, hmem, h0, h2, hk⟩
  · rw [ite_eq_right (not_not_intro hz)] at s1
    have hsc := sc_of_keep hp hne hz
    obtain ⟨v3, s2, k3, e0_3, e3_3, e4_3, e6_3, -⟩ := b3_step v2 _ (by rw [e0_2]; exact h0_1) hsc
    have hact_f : (HeapState.ctxField (0x50 + 8 * c.g.sc) 8 (c.H.active c.g.sc)) ∈ c.H.fields := by
      unfold HeapState.fields HeapState.ctxFields
      simp only [List.mem_append, List.mem_map, List.mem_range]
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr
        ⟨c.g.sc, hsc, rfl⟩))))))))
    have hactF : Readable _ (activeAddr c.g.sc) 8 ∧
        memLoad _ (activeAddr c.g.sc) 64 = (c.H.active c.g.sc).setWidth 64 :=
      hmem1.fields _ hact_f
    obtain ⟨v4, s4, k4, e3_4, e4_4, e6_4, -, -, -⟩ := b5_step v3 _ (ga := c.g.addr) (by rw [e0_3, e0_2]; exact h0_1)
      (by rw [e3_3, e3_2]; exact h3_1) hsc hactF.1 (hactF.2.trans (BitVec.setWidth_eq _))
    rw [ite_eq_left hact] at s4
    obtain ⟨o, hex, hret, hmem, h0, h2, hk⟩ := fin (((k1.trans k2).trans k3).trans k4)
      (by rw [e3_4, e3_3, e3_2]; exact h3_1) (by rw [e4_4, e4_3, e4_2]; exact h4_1)
      (by rw [e6_4, e6_3, e6_2]; exact h6_1)
    refine ⟨o, (ExecWithin.step2 func_nontrivial_free (N := 13) (M := 12) (by decide) (by decide) (by decide)
      (by decide) s0 s0b
      (ExecWithin.step func_nontrivial_free (N := 2) (by decide) (by decide) s1
        (ExecWithin.step func_nontrivial_free (N := 2) (by decide) (by decide) s2
          (ExecWithin.step func_nontrivial_free (N := 4) (by decide) (by decide) s4 hex)))).mono
      (by omega), hret, _, (0, 0), NtfRel.orOnly (Or.inr hact) capacity, hmem, h0, h2, hk⟩

/-! ## Ring facts the requeue run reads -/

theorem orMeta_congr {g g' : Meta} (h : g'.addr = g.addr) (idx : Nat) : orMeta g' idx = orMeta g idx := by
  funext x; unfold orMeta; rw [h]


/-- A full group that does not head its ring is on no ring. -/
theorem off_ring {E : HeapEnv} {H : HeapState} (hwf : HeapWF E H) {g : Meta} (hg : g ∈ H.metas)
    (hz : g.freed ||| g.avail = 0) (hact : H.active g.sc ≠ g.addr) : g.addr ∉ H.ringed := by
  intro hr
  obtain ⟨sc, hsc, hin⟩ := List.mem_flatMap.1 hr
  obtain ⟨-, g', hg', hga', hsc'⟩ := hwf.ringClass sc g.addr hin
  have hgg := hwf.layout.meta_unique hg hg' hga'
  subst hgg
  rw [← hsc'] at hin
  have hfz : g'.freed = 0 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have := congrArg (fun x => x.getLsbD i) hz
    have h0 : (0 : BitVec 32).getLsbD i = false := by simp
    simp only [BitVec.getLsbD_or, h0, Bool.or_eq_false_iff] at this
    rw [this.1, h0]
  cases hrs : H.rings g'.sc with
  | nil => rw [hrs] at hin; exact absurd hin List.not_mem_nil
  | cons a l =>
    rw [hrs] at hin
    rcases List.mem_cons.1 hin with h | h
    · apply hact; unfold HeapState.active; rw [hrs, ← h]; rfl
    · have := (hwf.ringTail g'.sc g'.addr (by rw [hrs]; exact h) g' hg' rfl).2
      exact this hfz

/-- The head and tail of a non-empty ring: metas, and the head's `prev` is the tail. -/
theorem ring_ends {E : HeapEnv} {H : HeapState} (hwf : HeapWF E H) {sc : Nat}
    (hne : H.rings sc ≠ []) :
    ∃ hdm ∈ H.metas, ∃ tlm ∈ H.metas, hdm.addr = (H.rings sc).headD 0 ∧
      tlm.addr = (H.rings sc).getLastD 0 ∧ hdm.prev = tlm.addr ∧
      hdm.addr ∈ H.rings sc ∧ tlm.addr ∈ H.rings sc := by
  cases hrs : H.rings sc with
  | nil => exact absurd hrs hne
  | cons a l =>
    have hlen : 0 < (H.rings sc).length := by rw [hrs]; simp
    obtain ⟨hdm, hh, hha, hhp, -⟩ := hwf.ringLinked sc 0 hlen
    have hlast : (a :: l).getLastD 0 ∈ (a :: l) := by
      rw [List.getLastD_eq_getLast?]; simp [List.getLast?_eq_some_getLast, List.getLast_mem]
    obtain ⟨-, tlm, ht, hta, -⟩ := hwf.ringClass sc ((a :: l).getLastD 0) (by rw [hrs]; exact hlast)
    refine ⟨hdm, hh, tlm, ht, ?_, hta, ?_, ?_, ?_⟩
    · rw [hha]; simp [hrs]
    · rw [hhp, hta]; simp only [hrs, List.length_cons]
      rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?]
      simp
    · rw [hha]; simp [hrs]
    · rw [hta]; exact hlast

theorem kept_into {m0 m1 : KernelData} {W : List Range} (hk : KeptBytes m0 m1 W)
    {x : BitVec 64} {n : Nat} (v : BitVec n) {r : Range} (hr : r ∈ W) (hx : Within (x, n / 8) r)
    (hlow : r.1.toNat + r.2 ≤ Memory.userLimit) : KeptBytes m0 (memStore m1 x v) W :=
  hk.absorb (KeptBytes.store m1 x v) fun w hw => by
    rw [List.mem_singleton] at hw; subst hw; exact ⟨r, hr, hx.1, hx.2, hlow⟩

theorem struct_in_foot {H : HeapState} {a : BitVec 64} (ha : a ∈ H.metaAddrs ++ H.freeAddrs)
    (S : Range) : (a, metaBytes) ∈ S :: H.footprint := by
  unfold HeapState.footprint
  exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_cons_of_mem _
    (List.mem_map.2 ⟨_, ha, rfl⟩)))

theorem ctx_in_foot (H : HeapState) (S : Range) : (ctxAddr, ctxSize) ∈ S :: H.footprint := by
  unfold HeapState.footprint
  exact List.mem_cons_of_mem _ (List.mem_append_left _ List.mem_cons_self)

/-- A stack range is apart from every meta struct and from the context. -/
theorem stack_struct {c : NtfCtx} {args : Regs} {m : KernelData} (hp : NtfPre c args m)
    {w : Range} (hw : Within w c.stack) {a : BitVec 64}
    (ha : a ∈ c.H.metaAddrs ++ c.H.freeAddrs) : NumDisjoint (a, metaBytes) w := by
  obtain ⟨r, hr, -, hwr, -⟩ := hp.inv.1.layout.struct_within ha
  exact NumDisjoint.within hwr hw (hp.stackRegions r hr)

theorem stack_ctx {c : NtfCtx} {args : Regs} {m : KernelData} (hp : NtfPre c args m)
    {w : Range} (hw : Within w c.stack) : NumDisjoint (ctxAddr, ctxSize) w :=
  NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ hw hp.stackCtx.symm

set_option maxHeartbeats 1000000 in
/-- **The runs that re-queue a full group** (`NtfRel.requeue`): off its ring, it goes to the
ring's tail (`b11`) or forms the ring alone (`b67`), then `a_or`. -/
theorem requeue_run {c : NtfCtx} {args : Regs} {m : KernelData} (hp : NtfPre c args m)
    (hne : selfMask c.idx + (c.g.freed ||| c.g.avail) ≠ allMask32 c.g)
    (hz : c.g.freed ||| c.g.avail = 0) (hact : c.H.active c.g.sc ≠ c.g.addr) :
    ∃ o, ExecWithin image 96 (atBlock 0 Fn.nontrivial_free.b0 args m) o ∧ ntfSpec.post c o := by
  have capacity := retainStride_of_nonlast (hp.inv.1.metaOk _ hp.hg).2.2.2.1
    hp.idxLe hp.availClear hp.freedClear hne
  obtain ⟨hargs, hm⟩ := hp.holds
  subst hargs hm
  have he := Entry.of hp
  have hwf := he.wf
  have hl := hwf.layout
  obtain ⟨hmem1, hinj1, hk1, hF1, lpush, lret, hW⟩ := after_push hp he
  have hidx : c.idx < 32 := by
    have := hp.idxLe; have := (hp.inv.1.metaOk c.g hp.hg).1; omega
  have hsc := sc_of_keep hp hne hz
  have hoff := off_ring hwf hp.hg hz hact
  obtain ⟨-, -, hprev0, hnext0⟩ := hwf.offRing c.g hp.hg hoff
  have hga : c.g.addr ∈ c.H.metaAddrs ++ c.H.freeAddrs :=
    List.mem_append_left _ (List.mem_map_of_mem hp.hg)
  obtain ⟨wpush, wret⟩ := slots_within hp he
  -- b0 … b9
  obtain ⟨v0, v1, s0, s0b, k1, h3_1, h4_1, h0_1, h6_1, h7_1, -, h23_1, -, -⟩ := b01_step c.call.args c.call.mem
    (g := c.g) hp.rdi hp.rsi hidx hW hF1.word.1 hF1.freed.1 hF1.avail.1 hF1.word8 hF1.word16
    hF1.freed.2 hF1.avail.2
  rw [ite_eq_right hne] at s0b
  obtain ⟨v2, s1, k2, e0_2, e3_2, e4_2, e6_2, e23_2⟩ := b2_step v1 _ h7_1
  rw [ite_eq_right (not_not_intro hz)] at s1
  obtain ⟨v3, s2, k3, e0_3, e3_3, e4_3, e6_3, e23_3⟩ := b3_step v2 _ (by rw [e0_2]; exact h0_1) hsc
  have hact_f : (HeapState.ctxField (0x50 + 8 * c.g.sc) 8 (c.H.active c.g.sc)) ∈ c.H.fields := by
    unfold HeapState.fields HeapState.ctxFields
    simp only [List.mem_append, List.mem_map, List.mem_range]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr
      ⟨c.g.sc, hsc, rfl⟩))))))))
  have hactF : Readable _ (activeAddr c.g.sc) 8 ∧
      memLoad _ (activeAddr c.g.sc) 64 = (c.H.active c.g.sc).setWidth 64 :=
    hmem1.fields _ hact_f
  obtain ⟨v4, s4, k4, e3_4, e4_4, e6_4, e23_4, h8_4, h2_4⟩ := b5_step v3 _ (ga := c.g.addr)
    (by rw [e0_3, e0_2]; exact h0_1) (by rw [e3_3, e3_2]; exact h3_1) hsc hactF.1
    (hactF.2.trans (BitVec.setWidth_eq _))
  rw [ite_eq_right hact] at s4
  have h3_4 : Value.get 64 v4[3] = c.g.addr := by rw [e3_4, e3_3, e3_2]; exact h3_1
  obtain ⟨v5, s5, k5, e2_5, e3_5, e4_5, e6_5, e8_5, e23_5⟩ := b6_step v4 _ h3_4 hF1.next.1
    (hF1.next.2.trans hnext0)
  obtain ⟨v6, s7, k6, e2_6, e3_6, e4_6, e6_6, e8_6, e23_6⟩ := b8_step v5 _
    (by rw [e3_5]; exact h3_4) hF1.prev.1 (hF1.prev.2.trans hprev0)
  obtain ⟨v7, s9, k7, e3_7, e4_7, e6_7, e8_7, e23_7, h0_7, h2_7⟩ := b10_step v6 _
    (by rw [e8_6, e8_5]; exact h8_4) (by rw [e2_6, e2_5]; exact h2_4) hsc hactF.1
    (hactF.2.trans (BitVec.setWidth_eq _))
  have h3_7 : Value.get 64 v7[3] = c.g.addr := by rw [e3_7, e3_6, e3_5]; exact h3_4
  have h4_7 : Value.get 64 v7[4] = c.call.rsp - 24 := by
    rw [e4_7, e4_6, e4_5, e4_4, e4_3, e4_2]; exact h4_1
  have h6_7 : Value.get 64 v7[6] = BitVec.setWidth 64 (selfMask c.idx) := by
    rw [e6_7, e6_6, e6_5, e6_4, e6_3, e6_2]; exact h6_1
  have h23_7 : Value.get 128 v7[23] = pairOf c.g.addr := by
    rw [e23_7, e23_6, e23_5, e23_4, e23_3, e23_2]; exact h23_1
  have hk7 : NKeep c.call.args v7 :=
    (((((k1.trans k2).trans k3).trans k4).trans k5).trans k6).trans k7
  have hlowg := hl.struct_low hga
  obtain ⟨hrdg, hwrg⟩ := HeapInv.struct_writable hl hmem1 hga
  rw [hp.codeOk] at hwrg
  have hlB : HeapLayout c.E (queueState c.H c.g) :=
    (hl.setRing _ _).updMetas (queueMeta_shape _ _ _)
  by_cases hhd : c.H.active c.g.sc = 0
  · -- the ring is empty: `b67`
    rw [ite_eq_left hhd] at s9
    have hr : c.H.rings c.g.sc = [] := by
      cases hrs : c.H.rings c.g.sc with
      | nil => rfl
      | cons a l =>
        exfalso
        obtain ⟨-, x, hx, hxa, -⟩ := hwf.ringClass c.g.sc a (by rw [hrs]; exact List.mem_cons_self)
        have hne0 := hl.meta_ne_zero (List.mem_append_left _ (List.mem_map_of_mem hx))
        apply hne0; rw [hxa]
        have : c.H.active c.g.sc = a := by unfold HeapState.active; rw [hrs]; rfl
        rw [← this, hhd]
    have hw16 : Writable image.code (memStore c.call.mem (c.call.rsp - 8) (word c.call.args 3))
        c.g.addr 16 := hwrg.sub (Nat.le_refl _) (by unfold metaBytes; omega)
    have hwA : Writable image.code (memStore (memStore c.call.mem (c.call.rsp - 8)
        (word c.call.args 3)) c.g.addr (Value.get 128 v7[23])) (activeAddr c.g.sc) 8 := by
      rw [← hp.codeOk]
      exact Writable.memStore (hmem1.ctxRW.2.sub (activeAddr_within hsc).1
        (activeAddr_within hsc).2) _ _
    obtain ⟨v8, s66, k8, e3_8, e4_8, e6_8⟩ := b67_step v7 _ h3_7 (by rw [e8_7, e8_6, e8_5]; exact h8_4)
      h2_7 hsc hw16 hwA
    rw [h23_7] at s66
    have hmemB := HeapMem.queueEmpty hl hmem1 hinj1 hp.hg hsc hr
    have hkst := (KeptBytes.store _ c.g.addr (pairOf c.g.addr)).trans
      (KeptBytes.store (memStore (memStore c.call.mem (c.call.rsp - 8) (word c.call.args 3))
        c.g.addr (pairOf c.g.addr)) (activeAddr c.g.sc) c.g.addr)
    have hinjB := hinj1.of_space hkst.space
    have hkB := kept_into (kept_into hk1 (x := c.g.addr) (pairOf c.g.addr) (struct_in_foot hga c.stack)
        (by simp only [Within]; unfold metaBytes; omega) hlowg)
      c.g.addr (ctx_in_foot c.H c.stack) (activeAddr_within hsc)
      (by rw [ctxAddr_toNat]; unfold ctxSize Memory.userLimit; omega)
    have hlowA : (activeAddr c.g.sc).toNat + 8 ≤ Memory.userLimit := by
      rw [activeAddr_toNat hsc]; unfold Memory.userLimit; omega
    have apartW : ∀ {w : Range}, Within w c.stack → w.1.toNat + w.2 ≤ Memory.userLimit →
        ∀ w' ∈ [(c.g.addr, 128 / 8)] ++ [(activeAddr c.g.sc, 64 / 8)],
          w'.1.toNat + w'.2 ≤ Memory.userLimit ∧ NumDisjoint w w' := by
      intro w hw hwl w' hw'
      simp only [List.mem_append, List.mem_singleton] at hw'
      rcases hw' with rfl | rfl
      · exact ⟨by simp only; unfold metaBytes at hlowg; omega, (NumDisjoint.within
          (show Within (c.g.addr, 128 / 8) (c.g.addr, metaBytes) by
            simp only [Within]; unfold metaBytes; omega) ⟨Nat.le_refl _, Nat.le_refl _⟩
          (stack_struct hp hw hga)).symm⟩
      · exact ⟨hlowA, (NumDisjoint.within (activeAddr_within hsc) ⟨Nat.le_refl _, Nat.le_refl _⟩
          (stack_ctx hp hw)).symm⟩
    have hpushB : memLoad (memStore (memStore (memStore c.call.mem (c.call.rsp - 8)
        (word c.call.args 3)) c.g.addr (pairOf c.g.addr)) (activeAddr c.g.sc) c.g.addr)
        (c.call.rsp - 8) 64 = word c.call.args 3 := by
      rw [hkst.load_disj hinj1 (by rw [he.rsp8]; have := hp.stackHigh; omega)
        (fun w hw => apartW wpush (by simp only; rw [he.rsp8]; have := hp.stackHigh; omega) w hw)]
      exact lpush
    have hretB : memLoad (memStore (memStore (memStore c.call.mem (c.call.rsp - 8)
        (word c.call.args 3)) c.g.addr (pairOf c.g.addr)) (activeAddr c.g.sc) c.g.addr)
        c.call.rsp 64 = c.call.ret := by
      rw [hkst.load_disj hinj1 (by have := hp.stackHigh; omega)
        (fun w hw => apartW wret (by simp only; have := hp.stackHigh; omega) w hw)]
      exact lret
    have hgB : queueMeta c.g ((c.H.rings c.g.sc).headD c.g.addr)
        ((c.H.rings c.g.sc).getLastD c.g.addr) c.g ∈ (queueState c.H c.g).metas :=
      mem_updMetas hp.hg
    have hgBF := MetaFacts.of_fields fun f hf => hmemB.fields f (HeapState.mem_fields_meta hgB hf)
    obtain ⟨o, hex, hret, hmem, h0, h2, hk⟩ := finish hp he hlB hmemB hgB
      (queueMeta_shape _ _ _ _).addr hinjB hkB hpushB hretB (hk7.trans k8)
      (by rw [e3_8]; exact h3_7) (by rw [e4_8]; exact h4_7) (by rw [e6_8]; exact h6_7)
      (by have := hgBF.freed.2; rwa [(queueMeta_shape _ _ _ c.g).addr] at this)
    refine ⟨o, (ExecWithin.step2 func_nontrivial_free (N := 13) (M := 12) (by decide) (by decide) (by decide)
      (by decide) s0 s0b
      (ExecWithin.step func_nontrivial_free (N := 2) (by decide) (by decide) s1
        (ExecWithin.step func_nontrivial_free (N := 2) (by decide) (by decide) s2
          (ExecWithin.step func_nontrivial_free (N := 4) (by decide) (by decide) s4
            (ExecWithin.step func_nontrivial_free (N := 2) (by decide) (by decide) s5
              (ExecWithin.step func_nontrivial_free (N := 2) (by decide) (by decide) s7
                (ExecWithin.step func_nontrivial_free (N := 4) (by decide) (by decide) s9
                  (ExecWithin.step func_nontrivial_free (N := 3) (by decide) (by decide) s66
                    hex)))))))).mono (by omega), hret, _, (0, 0),
      NtfRel.requeue hz hact hsc capacity, ?_, h0, h2, hk⟩
    rw [orMeta_congr (queueMeta_shape _ _ _ c.g).addr] at hmem
    exact hmem
  · -- the ring is not empty: `b11` puts `g` between its tail and head
    rw [ite_eq_right hhd] at s9
    have hne : c.H.rings c.g.sc ≠ [] := by
      intro hrs; apply hhd; unfold HeapState.active; rw [hrs]; rfl
    obtain ⟨hdm, hhm, tlm, htm, hdma, htla, hprev, hdin, htin⟩ := ring_ends hwf hne
    have hhdA : c.H.active c.g.sc = hdm.addr := by rw [hdma]; rfl
    have hgh : c.g.addr ≠ hdm.addr := fun h => hoff (h ▸ mem_ringed hsc hdin)
    have hgt : c.g.addr ≠ tlm.addr := fun h => hoff (h ▸ mem_ringed hsc htin)
    have hha : hdm.addr ∈ c.H.metaAddrs ++ c.H.freeAddrs :=
      List.mem_append_left _ (List.mem_map_of_mem hhm)
    have hta : tlm.addr ∈ c.H.metaAddrs ++ c.H.freeAddrs :=
      List.mem_append_left _ (List.mem_map_of_mem htm)
    have hlowh := hl.struct_low hha
    have hlowt := hl.struct_low hta
    obtain ⟨hrdh, hwrh⟩ := HeapInv.struct_writable hl hmem1 hha
    obtain ⟨hrdt, hwrt⟩ := HeapInv.struct_writable hl hmem1 hta
    rw [hp.codeOk] at hwrh hwrt
    have hDgh := hl.structs_disjoint hga hha hgh
    have hDgt := hl.structs_disjoint hga hta hgt
    have hdF := MetaFacts.of_fields fun f hf => hmem1.fields f (HeapState.mem_fields_meta hhm hf)
    have eg8 : (c.g.addr + 8).toNat = c.g.addr.toNat + 8 :=
      toNat_add_small (c := 8) (by unfold metaBytes at hlowg; unfold Memory.userLimit at hlowg; omega)
    have et8 : (tlm.addr + 8).toNat = tlm.addr.toNat + 8 :=
      toNat_add_small (c := 8) (by unfold metaBytes at hlowt; unfold Memory.userLimit at hlowt; omega)
    unfold metaBytes at hlowg hlowh hlowt
    have hkM1 := KeptBytes.store (memStore c.call.mem (c.call.rsp - 8) (word c.call.args 3)) (c.g.addr + 8) hdm.addr
    have hkM2 := hkM1.trans (KeptBytes.store _ c.g.addr tlm.addr)
    have hkM3 := hkM2.trans (KeptBytes.store _ (tlm.addr + 8) c.g.addr)
    have hkM4 := hkM3.trans (KeptBytes.store _ hdm.addr c.g.addr)
    have hw1 : Writable image.code (memStore c.call.mem (c.call.rsp - 8) (word c.call.args 3)) (c.g.addr + 8) 8 :=
      hwrg.sub (by rw [eg8]; omega) (by rw [eg8]; unfold metaBytes; omega)
    have hgw : Writable image.code (memStore c.call.mem (c.call.rsp - 8) (word c.call.args 3)) c.g.addr 8 :=
      hwrg.sub (Nat.le_refl _) (by unfold metaBytes; omega)
    have htw : Writable image.code (memStore c.call.mem (c.call.rsp - 8) (word c.call.args 3)) (tlm.addr + 8) 8 :=
      hwrt.sub (by rw [et8]; omega) (by rw [et8]; unfold metaBytes; omega)
    have hhw : Writable image.code (memStore c.call.mem (c.call.rsp - 8) (word c.call.args 3)) hdm.addr 8 :=
      hwrh.sub (Nat.le_refl _) (by unfold metaBytes; omega)
    have htl : memLoad (memStore (memStore c.call.mem (c.call.rsp - 8) (word c.call.args 3)) (c.g.addr + 8) hdm.addr) hdm.addr 64 = tlm.addr := by
      rw [load_store_apart hinj1 rfl (by omega) (by rw [eg8]; omega)
        (by unfold NumDisjoint at hDgh ⊢; simp only at hDgh ⊢; rw [eg8]; unfold metaBytes at hDgh
            omega)]
      exact hdF.prev.2.trans hprev
    have hhd' : memLoad (memStore (memStore (memStore (memStore c.call.mem (c.call.rsp - 8) (word c.call.args 3)) (c.g.addr + 8) hdm.addr) c.g.addr tlm.addr) (tlm.addr + 8) c.g.addr) (c.g.addr + 8) 64 = hdm.addr := by
      rw [load_store_apart hinj1 hkM2.space (by rw [eg8]; omega)
          (by rw [et8]; omega)
          (by unfold NumDisjoint at hDgt ⊢; simp only at hDgt ⊢; rw [eg8, et8]
              unfold metaBytes at hDgt; omega),
        load_store_apart hinj1 hkM1.space (by rw [eg8]; omega) (by omega)
          (by unfold NumDisjoint; simp only; rw [eg8]; omega),
        memLoad_memStore_kernel image.code _ _ (by decide) (by decide) _ hw1]
    obtain ⟨v8, s10, k8, e3_8, e4_8, e6_8⟩ := b11_step v7 (memStore c.call.mem (c.call.rsp - 8) (word c.call.args 3)) (ga := c.g.addr) (hd := hdm.addr)
      (tl := tlm.addr) h3_7 (h0_7.trans hhdA) hw1 (hdF.prev.1.memStore _ _) htl
      (hgw.memStore _ _) ((htw.memStore _ _).memStore _ _)
      (((hrdg.sub (by rw [eg8]; omega) (by rw [eg8]; unfold metaBytes; omega)).memStore _ _).memStore
        _ _ |>.memStore _ _) hhd' (((hhw.memStore _ _).memStore _ _).memStore _ _)
    have hr : (c.H.rings c.g.sc).headD c.g.addr = hdm.addr := by
      rw [hdma]; cases h : c.H.rings c.g.sc with
      | nil => exact absurd h hne
      | cons a l => rfl
    have hrt : (c.H.rings c.g.sc).getLastD c.g.addr = tlm.addr := by
      rw [htla]; cases h : c.H.rings c.g.sc with
      | nil => exact absurd h hne
      | cons a l => rfl
    have hmemB := HeapMem.queueCons hl hmem1 hinj1 hp.hg hhm htm hgh hgt hne hr hrt
    have hinjB := hinj1.of_space hkM4.space
    have hkB := kept_into (kept_into (kept_into (kept_into hk1 (x := c.g.addr + 8) hdm.addr
        (struct_in_foot hga c.stack) (by simp only [Within]; rw [eg8]; unfold metaBytes; omega)
        (by unfold metaBytes; omega))
      (x := c.g.addr) tlm.addr (struct_in_foot hga c.stack)
        (by simp only [Within]; unfold metaBytes; omega) (by unfold metaBytes; omega))
      (x := tlm.addr + 8) c.g.addr (struct_in_foot hta c.stack)
        (by simp only [Within]; rw [et8]; unfold metaBytes; omega) (by unfold metaBytes; omega))
      (x := hdm.addr) c.g.addr (struct_in_foot hha c.stack)
        (by simp only [Within]; unfold metaBytes; omega) (by unfold metaBytes; omega)
    have apartW : ∀ {w : Range}, Within w c.stack →
        ∀ w' ∈ [(c.g.addr + 8, 64 / 8)] ++ [(c.g.addr, 64 / 8)] ++ [(tlm.addr + 8, 64 / 8)] ++
          [(hdm.addr, 64 / 8)], w'.1.toNat + w'.2 ≤ Memory.userLimit ∧ NumDisjoint w w' := by
      intro w hw w' hw'
      simp only [List.mem_append, List.mem_singleton] at hw'
      have sg := stack_struct hp hw hga
      have st := stack_struct hp hw hta
      have sh := stack_struct hp hw hha
      unfold NumDisjoint at sg st sh
      unfold metaBytes at sg st sh
      rcases hw' with ((rfl | rfl) | rfl) | rfl
      · refine ⟨by simp only; rw [eg8]; omega, ?_⟩; unfold NumDisjoint; simp only at sg ⊢; rw [eg8]
        omega
      · refine ⟨by simp only; omega, ?_⟩; unfold NumDisjoint; simp only at sg ⊢; omega
      · refine ⟨by simp only; rw [et8]; omega, ?_⟩; unfold NumDisjoint; simp only at st ⊢; rw [et8]
        omega
      · refine ⟨by simp only; omega, ?_⟩; unfold NumDisjoint; simp only at sh ⊢; omega
    have hpushB : memLoad (memStore (memStore (memStore (memStore (memStore c.call.mem (c.call.rsp - 8) (word c.call.args 3)) (c.g.addr + 8) hdm.addr) c.g.addr tlm.addr) (tlm.addr + 8) c.g.addr) hdm.addr c.g.addr) (c.call.rsp - 8) 64 = word c.call.args 3 := by
      rw [hkM4.load_disj hinj1 (by rw [he.rsp8]; have := hp.stackHigh; omega)
        (fun w hw => apartW wpush w hw)]
      exact lpush
    have hretB : memLoad (memStore (memStore (memStore (memStore (memStore c.call.mem (c.call.rsp - 8) (word c.call.args 3)) (c.g.addr + 8) hdm.addr) c.g.addr tlm.addr) (tlm.addr + 8) c.g.addr) hdm.addr c.g.addr) c.call.rsp 64 = c.call.ret := by
      rw [hkM4.load_disj hinj1 (by have := hp.stackHigh; omega) (fun w hw => apartW wret w hw)]
      exact lret
    have hgB : queueMeta c.g ((c.H.rings c.g.sc).headD c.g.addr)
        ((c.H.rings c.g.sc).getLastD c.g.addr) c.g ∈ (queueState c.H c.g).metas :=
      mem_updMetas hp.hg
    have hgBF := MetaFacts.of_fields fun f hf => hmemB.fields f (HeapState.mem_fields_meta hgB hf)
    obtain ⟨o, hex, hret, hmem, h0, h2, hk⟩ := finish hp he hlB hmemB hgB
      (queueMeta_shape _ _ _ _).addr hinjB hkB hpushB hretB (hk7.trans k8)
      (by rw [e3_8]; exact h3_7) (by rw [e4_8]; exact h4_7) (by rw [e6_8]; exact h6_7)
      (by have := hgBF.freed.2; rwa [(queueMeta_shape _ _ _ c.g).addr] at this)
    refine ⟨o, (ExecWithin.step2 func_nontrivial_free (N := 13) (M := 12) (by decide) (by decide) (by decide)
      (by decide) s0 s0b
      (ExecWithin.step func_nontrivial_free (N := 2) (by decide) (by decide) s1
        (ExecWithin.step func_nontrivial_free (N := 2) (by decide) (by decide) s2
          (ExecWithin.step func_nontrivial_free (N := 4) (by decide) (by decide) s4
            (ExecWithin.step func_nontrivial_free (N := 2) (by decide) (by decide) s5
              (ExecWithin.step func_nontrivial_free (N := 2) (by decide) (by decide) s7
                (ExecWithin.step func_nontrivial_free (N := 4) (by decide) (by decide) s9
                  (ExecWithin.step func_nontrivial_free (N := 8) (by decide) (by decide) s10
                    hex)))))))).mono (by omega), hret, _, (0, 0),
      NtfRel.requeue hz hact hsc capacity, ?_, h0, h2, hk⟩
    rw [orMeta_congr (queueMeta_shape _ _ _ c.g).addr] at hmem
    exact hmem

end Ntf

end ProvableZdr.Mallocng
