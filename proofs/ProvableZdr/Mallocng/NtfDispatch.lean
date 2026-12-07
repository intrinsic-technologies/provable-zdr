import ProvableZdr.Mallocng.NtfDequeue

/-!
# `nontrivial_free`: the `okay_to_free` dispatch

From block 14 (the last used slot is being freed) to the release paths (`dequeue`, the usage
update, `free_group`) or, when `okay_to_free` declines, to `a_or` (blocks 32–34, 12). Each
lemma starts at one block and carries the memory as `MidMem c c.H` (nothing is written before
the `dequeue`).
-/

namespace ProvableZdr.Mallocng

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c

namespace Ntf

theorem add_arith2 (a b d B : Nat) (h : a + b ≤ d) : a + (b + B) ≤ d + B := by omega

theorem add_arith5 (a b c d f e B : Nat) (h : a + b + c + d + f ≤ e) :
    a + (b + (c + (d + (f + B)))) ≤ e + B := by omega

theorem add_arith6 (a b c d f g e B : Nat) (h : a + b + c + d + f + g ≤ e) :
    a + (b + (c + (d + (f + (g + B))))) ≤ e + B := by omega

theorem le_add_of_le {a d : Nat} (B : Nat) (h : a ≤ d) : a ≤ d + B := Nat.le_trans h (Nat.le_add_right _ _)

section Mid

variable {c : NtfCtx} (hp : NtfPre c c.call.args c.call.mem) (he : Entry c c.call.args c.call.mem)
include hp he

/-- The recursion hypothesis, as every lemma of the dispatch takes it. -/
abbrev Rec (c : NtfCtx) : Prop :=
  SatisfiesWithin image "nontrivial_free" (ntfSpecLt (64 - c.g.sc)) (fun c' => ntfBound (64 - c'.g.sc))

/-- **Block 20**: `g` is on no ring; the usage update and `free_group`. -/
theorem from20 (hall : selfMask c.idx + (c.g.freed ||| c.g.avail) = allMask32 c.g)
    (hsc : c.g.sc < 48) (hn : c.g.next = 0) {mm : KernelData} (hm : MidMem c c.H mm) {v : Regs}
    (hk : NKeep c.call.args v) (h3 : Value.get 64 v[3] = c.g.addr)
    (h4 : Value.get 64 v[4] = c.call.rsp - 24) (h23 : Value.get 128 v[23] = pairOf c.g.addr)
    (h0 : Value.get 64 v[0] = BitVec.ofNat 64 c.g.sc) (h2 : Value.get 64 v[2] = BitVec.ofNat 64 c.g.sc)
    (h10 : Value.get 64 v[10] = BitVec.ofNat 64 c.g.lastIdx) (rec : Rec c) :
    ∃ o, ExecWithin image (220 + ntfBound (64 - c.g.sc - 1))
      (atBlock 20 Fn.nontrivial_free.b20 v mm) o ∧ ntfSpec.post c o := by
  have hU := (ring_off hp.inv.1 hp.hg hn).2
  obtain ⟨v1, s20, k20, e0, -, e2, e3, e4, -, -, -, e10, e23, e8⟩ := b20_step v mm
  obtain ⟨o, x, hpost⟩ := from44 hp he hall hsc (hU ▸ hm) (hk.trans k20) (by rw [e3]; exact h3)
    (by rw [e4]; exact h4) (by rw [e23]; exact h23) (by rw [e0]; exact h0) e8 (by rw [e2]; exact h2)
    (by rw [e10]; exact h10) rec
  exact ⟨o, (ExecWithin.step func_nontrivial_free (N := 8) (by decide) (by decide) s20 x).mono
    (by exact add_arith2 8 210 220 _ (by decide)), hpost⟩

/-- **Block 39**: read the head; `g` alone on its ring (block 28) or with neighbours (block 40). -/
theorem from39 (hall : selfMask c.idx + (c.g.freed ||| c.g.avail) = allMask32 c.g)
    (hsc : c.g.sc < 48) (hn0 : c.g.next ≠ 0) {mm : KernelData} (hm : MidMem c c.H mm) {v : Regs}
    (hk : NKeep c.call.args v) (h3 : Value.get 64 v[3] = c.g.addr)
    (h4 : Value.get 64 v[4] = c.call.rsp - 24) (h23 : Value.get 128 v[23] = pairOf c.g.addr)
    (h2 : Value.get 64 v[2] = BitVec.ofNat 64 c.g.sc) (h9 : Value.get 64 v[9] = c.g.next)
    (rec : Rec c) :
    ∃ o, ExecWithin image (310 + ntfBound (64 - c.g.sc - 1))
      (atBlock 39 Fn.nontrivial_free.b39 v mm) o ∧ ntfSpec.post c o := by
  have hA := active_fact hm.mem hsc
  obtain ⟨v1, s39, k39, -, e2, e3, e4, -, -, e9, -, e23, e0, e8⟩ :=
    b39_step v mm (ga := c.g.addr) (nx := c.g.next) h2 h3 h9 hsc hA.1 hA.2
  by_cases hng : c.g.addr = c.g.next
  · rw [ite_eq_left hng] at s39
    have hact := (ring_alone hp.inv.1 hp.hg hng.symm).2.2.1
    obtain ⟨o, x, hpost⟩ := deq_alone hp he hall hng.symm hm (hk.trans k39) (by rw [e3]; exact h3)
      (by rw [e4]; exact h4) (by rw [e23]; exact h23) e8 (by rw [e2]; exact h2)
      (by rw [e0]; exact hact) rec
    exact ⟨o, (ExecWithin.step func_nontrivial_free (N := 8) (by decide) (by decide) s39 x).mono
      (by exact add_arith2 8 260 310 _ (by decide)), hpost⟩
  · rw [ite_eq_right hng] at s39
    obtain ⟨o, x, hpost⟩ := deq_multi hp he hall hn0 (Ne.symm hng) hm (hk.trans k39)
      (by rw [e3]; exact h3) (by rw [e4]; exact h4) (by rw [e23]; exact h23) e8
      (by rw [e2]; exact h2) (by rw [e9]; exact h9) e0 rec
    exact ⟨o, (ExecWithin.step func_nontrivial_free (N := 8) (by decide) (by decide) s39 x).mono
      (by exact add_arith2 8 300 310 _ (by decide)), hpost⟩

/-- **Block 19**: `okay_to_free` said yes; `g` on no ring (block 20) or on one (block 39). -/
theorem from19 (hall : selfMask c.idx + (c.g.freed ||| c.g.avail) = allMask32 c.g)
    (hsc : c.g.sc < 48) {mm : KernelData} (hm : MidMem c c.H mm) {v : Regs}
    (hk : NKeep c.call.args v) (h3 : Value.get 64 v[3] = c.g.addr)
    (h4 : Value.get 64 v[4] = c.call.rsp - 24) (h23 : Value.get 128 v[23] = pairOf c.g.addr)
    (h0 : Value.get 64 v[0] = BitVec.ofNat 64 c.g.sc) (h2 : Value.get 64 v[2] = BitVec.ofNat 64 c.g.sc)
    (h9 : Value.get 64 v[9] = c.g.next) (h10 : Value.get 64 v[10] = BitVec.ofNat 64 c.g.lastIdx)
    (rec : Rec c) :
    ∃ o, ExecWithin image (320 + ntfBound (64 - c.g.sc - 1))
      (atBlock 19 Fn.nontrivial_free.b19 v mm) o ∧ ntfSpec.post c o := by
  obtain ⟨v1, s19, k19, e0, -, e2, e3, e4, -, -, -, e9, e10, e23⟩ := b19_step v mm h9
  by_cases hn : c.g.next = 0
  · rw [ite_eq_left hn] at s19
    obtain ⟨o, x, hpost⟩ := from20 hp he hall hsc hn hm (hk.trans k19) (by rw [e3]; exact h3)
      (by rw [e4]; exact h4) (by rw [e23]; exact h23) (by rw [e0]; exact h0)
      (by rw [e2]; exact h2) (by rw [e10]; exact h10) rec
    exact ⟨o, (ExecWithin.step func_nontrivial_free (N := 8) (by decide) (by decide) s19 x).mono
      (by exact add_arith2 8 220 320 _ (by decide)), hpost⟩
  · rw [ite_eq_right hn] at s19
    obtain ⟨o, x, hpost⟩ := from39 hp he hall hsc hn hm (hk.trans k19) (by rw [e3]; exact h3)
      (by rw [e4]; exact h4) (by rw [e23]; exact h23) (by rw [e2]; exact h2)
      (by rw [e9]; exact h9) rec
    exact ⟨o, (ExecWithin.step func_nontrivial_free (N := 8) (by decide) (by decide) s19 x).mono
      (by exact add_arith2 8 310 320 _ (by decide)), hpost⟩

/-- **Block 35** (no mapping: `okay_to_free` says yes): as block 19, through block 36. -/
theorem from35 (hall : selfMask c.idx + (c.g.freed ||| c.g.avail) = allMask32 c.g)
    (hsc : c.g.sc < 48) {mm : KernelData} (hm : MidMem c c.H mm) {v : Regs}
    (hk : NKeep c.call.args v) (h3 : Value.get 64 v[3] = c.g.addr)
    (h4 : Value.get 64 v[4] = c.call.rsp - 24) (h23 : Value.get 128 v[23] = pairOf c.g.addr)
    (h0 : Value.get 64 v[0] = BitVec.ofNat 64 c.g.sc)
    (h9 : Value.get 64 v[9] = c.g.next) (h10 : Value.get 64 v[10] = BitVec.ofNat 64 c.g.lastIdx)
    (rec : Rec c) :
    ∃ o, ExecWithin image (330 + ntfBound (64 - c.g.sc - 1))
      (atBlock 35 Fn.nontrivial_free.b35 v mm) o ∧ ntfSpec.post c o := by
  obtain ⟨v1, s35, k35, e0, -, e3, e4, -, -, -, e9, e10, e23, e2⟩ := b35_step v mm h9 h0 hsc
  by_cases hn : c.g.next = 0
  · rw [ite_eq_left hn] at s35
    obtain ⟨v2, s36, k36, f0, -, f2, f3, f4, -, -, -, -, f10, f23⟩ := b36_step v1 mm
    obtain ⟨o, x, hpost⟩ := from20 hp he hall hsc hn hm ((hk.trans k35).trans k36)
      (by rw [f3, e3]; exact h3) (by rw [f4, e4]; exact h4) (by rw [f23, e23]; exact h23)
      (by rw [f0, e0]; exact h0) (by rw [f2]; exact e2) (by rw [f10, e10]; exact h10) rec
    exact ⟨o, (ExecWithin.step func_nontrivial_free (N := 8) (by decide) (by decide) s35
      (ExecWithin.step func_nontrivial_free (N := 8) (by decide) (by decide) s36 x)).mono
      (by exact add_arith3 8 8 220 330 _ (by decide)), hpost⟩
  · rw [ite_eq_right hn] at s35
    obtain ⟨o, x, hpost⟩ := from39 hp he hall hsc hn hm (hk.trans k35) (by rw [e3]; exact h3)
      (by rw [e4]; exact h4) (by rw [e23]; exact h23) e2 (by rw [e9]; exact h9) rec
    exact ⟨o, (ExecWithin.step func_nontrivial_free (N := 8) (by decide) (by decide) s35 x).mono
      (by exact add_arith2 8 310 330 _ (by decide)), hpost⟩

/-- **Block 24** (`g->next != g`: `okay_to_free` says yes): on no ring (block 44) or with
neighbours (blocks 25, 40). -/
theorem from24 (hall : selfMask c.idx + (c.g.freed ||| c.g.avail) = allMask32 c.g)
    (hsc : c.g.sc < 48) (hng : c.g.next ≠ c.g.addr) {mm : KernelData} (hm : MidMem c c.H mm)
    {v : Regs} (hk : NKeep c.call.args v) (h3 : Value.get 64 v[3] = c.g.addr)
    (h4 : Value.get 64 v[4] = c.call.rsp - 24) (h23 : Value.get 128 v[23] = pairOf c.g.addr)
    (h0 : Value.get 64 v[0] = BitVec.ofNat 64 c.g.sc) (h2 : Value.get 64 v[2] = BitVec.ofNat 64 c.g.sc)
    (h9 : Value.get 64 v[9] = c.g.next) (h10 : Value.get 64 v[10] = BitVec.ofNat 64 c.g.lastIdx)
    (rec : Rec c) :
    ∃ o, ExecWithin image (320 + ntfBound (64 - c.g.sc - 1))
      (atBlock 24 Fn.nontrivial_free.b24 v mm) o ∧ ntfSpec.post c o := by
  obtain ⟨v1, s24, k24, e0, -, e2, e3, e4, -, -, e9, e10, e23, e8⟩ := b24_step v mm h9
  by_cases hn : c.g.next = 0
  · rw [ite_eq_left hn] at s24
    have hU := (ring_off hp.inv.1 hp.hg hn).2
    obtain ⟨o, x, hpost⟩ := from44 hp he hall hsc (hU ▸ hm) (hk.trans k24) (by rw [e3]; exact h3)
      (by rw [e4]; exact h4) (by rw [e23]; exact h23) (by rw [e0]; exact h0) e8
      (by rw [e2]; exact h2) (by rw [e10]; exact h10) rec
    exact ⟨o, (ExecWithin.step func_nontrivial_free (N := 8) (by decide) (by decide) s24 x).mono
      (by exact add_arith2 8 210 320 _ (by decide)), hpost⟩
  · rw [ite_eq_right hn] at s24
    have hA := active_fact hm.mem hsc
    obtain ⟨v2, s25, k25, -, f2, f3, f4, -, -, f8, f9, -, f23, f0⟩ :=
      b25_step v1 mm e8 (by rw [e2]; exact h2) hsc hA.1 hA.2
    obtain ⟨o, x, hpost⟩ := deq_multi hp he hall hn hng hm ((hk.trans k24).trans k25)
      (by rw [f3, e3]; exact h3) (by rw [f4, e4]; exact h4) (by rw [f23, e23]; exact h23)
      (by rw [f8]; exact e8) (by rw [f2, e2]; exact h2) (by rw [f9, e9]; exact h9) f0 rec
    exact ⟨o, (ExecWithin.step func_nontrivial_free (N := 8) (by decide) (by decide) s24
      (ExecWithin.step func_nontrivial_free (N := 8) (by decide) (by decide) s25 x)).mono
      (by exact add_arith3 8 8 300 320 _ (by decide)), hpost⟩

/-- **Block 27**: `g` alone on its ring and released: read the head (`g`), then `dequeue`. -/
theorem from27 (hall : selfMask c.idx + (c.g.freed ||| c.g.avail) = allMask32 c.g)
    (hn : c.g.next = c.g.addr) {mm : KernelData} (hm : MidMem c c.H mm) {v : Regs}
    (hk : NKeep c.call.args v) (h3 : Value.get 64 v[3] = c.g.addr)
    (h4 : Value.get 64 v[4] = c.call.rsp - 24) (h23 : Value.get 128 v[23] = pairOf c.g.addr)
    (h8 : Value.get 64 v[8] = ctxAddr) (h2 : Value.get 64 v[2] = BitVec.ofNat 64 c.g.sc)
    (rec : Rec c) :
    ∃ o, ExecWithin image (270 + ntfBound (64 - c.g.sc - 1))
      (atBlock 27 Fn.nontrivial_free.b27 v mm) o ∧ ntfSpec.post c o := by
  obtain ⟨-, -, hact, hsc⟩ := ring_alone hp.inv.1 hp.hg hn
  have hA := active_fact hm.mem hsc
  obtain ⟨v1, s27, k27, -, e2, e3, e4, -, -, e8, -, -, e23, e0⟩ := b27_step v mm h8 h2 hsc hA.1 hA.2
  obtain ⟨o, x, hpost⟩ := deq_alone hp he hall hn hm (hk.trans k27) (by rw [e3]; exact h3)
    (by rw [e4]; exact h4) (by rw [e23]; exact h23) (by rw [e8]; exact h8) (by rw [e2]; exact h2)
    (by rw [e0]; exact hact) rec
  exact ⟨o, (ExecWithin.step func_nontrivial_free (N := 8) (by decide) (by decide) s27 x).mono
    (by exact add_arith2 8 260 270 _ (by decide)), hpost⟩

/-- **Blocks 32–34**: `okay_to_free` declined; `a_or` (block 12). With `mask = 0` the group is
alone on its ring, hence its head, so it is not re-queued. -/
theorem from32 (capacity : 16 * sizeClass c.g.sc ≤ c.g.stride) (hn : c.g.next = c.g.addr) {mm : KernelData} (hm : MidMem c c.H mm) {v : Regs}
    (hk : NKeep c.call.args v) (h3 : Value.get 64 v[3] = c.g.addr)
    (h4 : Value.get 64 v[4] = c.call.rsp - 24)
    (h6 : Value.get 64 v[6] = BitVec.setWidth 64 (selfMask c.idx))
    (h7 : Value.get 64 v[7] = BitVec.setWidth 64 (c.g.freed ||| c.g.avail))
    (h8 : Value.get 64 v[8] = ctxAddr) (h2 : Value.get 64 v[2] = BitVec.ofNat 64 c.g.sc)
    (h9 : Value.get 64 v[9] = c.g.next) :
    ∃ o, ExecWithin image 40 (atBlock 32 Fn.nontrivial_free.b32 v mm) o ∧ ntfSpec.post c o := by
  obtain ⟨-, -, hact, hsc⟩ := ring_alone hp.inv.1 hp.hg hn
  have Fm := MetaFacts.of_fields fun f hf => hm.mem.fields f (HeapState.mem_fields_meta hp.hg hf)
  have fin := fun {v : Regs} (hk : NKeep c.call.args v) (h3 : Value.get 64 v[3] = c.g.addr)
      (h4 : Value.get 64 v[4] = c.call.rsp - 24)
      (h6 : Value.get 64 v[6] = BitVec.setWidth 64 (selfMask c.idx)) =>
    finish hp he hm.lay hm.mem hp.hg rfl hm.inj hm.kept hm.push hm.ret hk h3 h4 h6 Fm.freed.2
  obtain ⟨v1, s32, k32, e2, e3, e4, e6, e8, e9, e23⟩ := b32_step v mm h7
  by_cases hz : c.g.freed ||| c.g.avail ≠ 0
  · rw [ite_eq_left hz] at s32
    obtain ⟨o, x, hret, hmem, h0', h2', hkept⟩ := fin (hk.trans k32) (by rw [e3]; exact h3)
      (by rw [e4]; exact h4) (by rw [e6]; exact h6)
    exact ⟨o, (ExecWithin.step func_nontrivial_free (N := 8) (by decide) (by decide) s32 x).mono
      (by decide), hret, _, (0, 0), NtfRel.orOnly (Or.inl hz) capacity, hmem, h0', h2', hkept⟩
  · rw [ite_eq_right hz] at s32
    have hA := active_fact hm.mem hsc
    obtain ⟨v2, s33, k33, f3, f4, f6, f23⟩ := b33_step v1 mm (sc := c.g.sc)
      (act := c.H.active c.g.sc) (nx := c.g.next) (by rw [e8]; exact h8) (by rw [e2]; exact h2) hsc
      (by rw [e9]; exact h9) hA.1 hA.2 (hact.trans hn.symm)
    obtain ⟨v3, s34, k34, g3, g4, g6, g23⟩ := b34_step v2 mm
    obtain ⟨o, x, hret, hmem, h0', h2', hkept⟩ := fin (((hk.trans k32).trans k33).trans k34)
      (by rw [g3, f3, e3]; exact h3) (by rw [g4, f4, e4]; exact h4) (by rw [g6, f6, e6]; exact h6)
    exact ⟨o, (ExecWithin.step func_nontrivial_free (N := 8) (by decide) (by decide) s32
      (ExecWithin.step func_nontrivial_free (N := 8) (by decide) (by decide) s33
        (ExecWithin.step func_nontrivial_free (N := 8) (by decide) (by decide) s34 x))).mono
      (by decide), hret, _, (0, 0), NtfRel.orOnly (Or.inr hact) capacity, hmem, h0', h2', hkept⟩

/-- **Block 26** (`g->next == g`): the bouncing check (`is_bouncing`, blocks 29–31), then the
release (block 27) or `a_or` (block 32). -/
theorem from26 (capacity : 16 * sizeClass c.g.sc ≤ c.g.stride) (hall : selfMask c.idx + (c.g.freed ||| c.g.avail) = allMask32 c.g)
    (hn : c.g.next = c.g.addr) {mm : KernelData} (hm : MidMem c c.H mm) {v : Regs}
    (hk : NKeep c.call.args v) (h3 : Value.get 64 v[3] = c.g.addr)
    (h4 : Value.get 64 v[4] = c.call.rsp - 24) (h23 : Value.get 128 v[23] = pairOf c.g.addr)
    (h0 : Value.get 64 v[0] = BitVec.ofNat 64 c.g.sc) (h2 : Value.get 64 v[2] = BitVec.ofNat 64 c.g.sc)
    (h6 : Value.get 64 v[6] = BitVec.setWidth 64 (selfMask c.idx))
    (h7 : Value.get 64 v[7] = BitVec.setWidth 64 (c.g.freed ||| c.g.avail))
    (h9 : Value.get 64 v[9] = c.g.next) (h10 : Value.get 64 v[10] = BitVec.ofNat 64 c.g.lastIdx)
    (rec : Rec c) :
    ∃ o, ExecWithin image (310 + ntfBound (64 - c.g.sc - 1))
      (atBlock 26 Fn.nontrivial_free.b26 v mm) o ∧ ntfSpec.post c o := by
  have hsc := (ring_alone hp.inv.1 hp.hg hn).2.2.2
  have hlast : c.g.lastIdx < 32 := (hp.inv.1.metaOk c.g hp.hg).1
  have keep := fun {v : Regs} (hk : NKeep c.call.args v) (h3 : Value.get 64 v[3] = c.g.addr)
      (h4 : Value.get 64 v[4] = c.call.rsp - 24)
      (h6 : Value.get 64 v[6] = BitVec.setWidth 64 (selfMask c.idx))
      (h7 : Value.get 64 v[7] = BitVec.setWidth 64 (c.g.freed ||| c.g.avail))
      (h8 : Value.get 64 v[8] = ctxAddr) (h2 : Value.get 64 v[2] = BitVec.ofNat 64 c.g.sc)
      (h9 : Value.get 64 v[9] = c.g.next) => from32 hp he capacity hn hm hk h3 h4 h6 h7 h8 h2 h9
  have rel := fun {v : Regs} (hk : NKeep c.call.args v) (h3 : Value.get 64 v[3] = c.g.addr)
      (h4 : Value.get 64 v[4] = c.call.rsp - 24) (h23 : Value.get 128 v[23] = pairOf c.g.addr)
      (h8 : Value.get 64 v[8] = ctxAddr) (h2 : Value.get 64 v[2] = BitVec.ofNat 64 c.g.sc) =>
    from27 hp he hall hn hm hk h3 h4 h23 h8 h2 rec
  obtain ⟨v1, s26, k26, -, e2, e3, e4, e6, e7, e9, e10, e23, e0, e8⟩ := b26_step v mm h0 hsc
  by_cases hb : 7 ≤ c.g.sc ∧ c.g.sc ≤ 38
  · rw [ite_eq_left hb] at s26
    obtain ⟨v2, s29, k29, -, f2, f3, f4, f6, f7, f8, f9, f10, f23⟩ := b29_step v1 mm e8 e0 hsc hb.1
      (ctxScratch_readable hp he hm (off := 0x370 + (c.g.sc - 7)) (w := 1) (by omega)) rfl
    by_cases hq : (memLoad mm (ctxAddr + BitVec.ofNat 64 (0x370 + (c.g.sc - 7))) 8).toNat ≤ 99
    · rw [ite_eq_left hq] at s29
      obtain ⟨o, x, hpost⟩ := rel ((hk.trans k26).trans k29) (by rw [f3, e3]; exact h3)
        (by rw [f4, e4]; exact h4) (by rw [f23, e23]; exact h23) (by rw [f8]; exact e8)
        (by rw [f2, e2]; exact h2)
      exact ⟨o, (ExecWithin.step func_nontrivial_free (N := 8) (by decide) (by decide) s26
        (ExecWithin.step func_nontrivial_free (N := 8) (by decide) (by decide) s29 x)).mono
        (by exact add_arith3 8 8 270 310 _ (by decide)), hpost⟩
    · rw [ite_eq_right hq] at s29
      obtain ⟨v3, s30, k30, g2, g3, g4, g6, g7, g8, g9, g10, g23, g1⟩ := b30_step v2 mm
        (k := c.g.lastIdx) (by rw [f8]; exact e8) (by rw [f2, e2]; exact h2)
        (by rw [f10, e10]; exact h10) hsc hlast
        (ctxScratch_readable hp he hm (off := 0x1d0 + 8 * c.g.sc) (w := 8) (by omega)) rfl
      by_cases hu : (memLoad mm (ctxAddr + BitVec.ofNat 64 (0x1d0 + 8 * c.g.sc)) 64).toNat <
          9 * (c.g.lastIdx + 1)
      · rw [ite_eq_left hu] at s30
        obtain ⟨o, x, hpost⟩ := keep (((hk.trans k26).trans k29).trans k30)
          (by rw [g3, f3, e3]; exact h3) (by rw [g4, f4, e4]; exact h4)
          (by rw [g6, f6, e6]; exact h6) (by rw [g7, f7, e7]; exact h7) (by rw [g8, f8]; exact e8)
          (by rw [g2, f2, e2]; exact h2) (by rw [g9, f9, e9]; exact h9)
        exact ⟨o, (ExecWithin.step func_nontrivial_free (N := 8) (by decide) (by decide) s26
          (ExecWithin.step func_nontrivial_free (N := 8) (by decide) (by decide) s29
            (ExecWithin.step func_nontrivial_free (N := 8) (by decide) (by decide) s30 x))).mono
          (by exact le_add_of_le _ (by decide)), hpost⟩
      · rw [ite_eq_right hu] at s30
        obtain ⟨v4, s31, k31, i2, i3, i4, i6, i7, i8, i9, -, i23⟩ := b31_step v3 mm g1 hlast
        by_cases h19 : c.g.lastIdx + 1 ≤ 19
        · rw [ite_eq_left h19] at s31
          obtain ⟨o, x, hpost⟩ := rel ((((hk.trans k26).trans k29).trans k30).trans k31)
            (by rw [i3, g3, f3, e3]; exact h3) (by rw [i4, g4, f4, e4]; exact h4)
            (by rw [i23, g23, f23, e23]; exact h23) (by rw [i8, g8, f8]; exact e8)
            (by rw [i2, g2, f2, e2]; exact h2)
          exact ⟨o, (ExecWithin.step func_nontrivial_free (N := 8) (by decide) (by decide) s26
            (ExecWithin.step func_nontrivial_free (N := 8) (by decide) (by decide) s29
              (ExecWithin.step func_nontrivial_free (N := 8) (by decide) (by decide) s30
                (ExecWithin.step func_nontrivial_free (N := 8) (by decide) (by decide) s31 x)))).mono
            (by exact add_arith5 8 8 8 8 270 310 _ (by decide)), hpost⟩
        · rw [ite_eq_right h19] at s31
          obtain ⟨o, x, hpost⟩ := keep ((((hk.trans k26).trans k29).trans k30).trans k31)
            (by rw [i3, g3, f3, e3]; exact h3) (by rw [i4, g4, f4, e4]; exact h4)
            (by rw [i6, g6, f6, e6]; exact h6) (by rw [i7, g7, f7, e7]; exact h7)
            (by rw [i8, g8, f8]; exact e8) (by rw [i2, g2, f2, e2]; exact h2)
            (by rw [i9, g9, f9, e9]; exact h9)
          exact ⟨o, (ExecWithin.step func_nontrivial_free (N := 8) (by decide) (by decide) s26
            (ExecWithin.step func_nontrivial_free (N := 8) (by decide) (by decide) s29
              (ExecWithin.step func_nontrivial_free (N := 8) (by decide) (by decide) s30
                (ExecWithin.step func_nontrivial_free (N := 8) (by decide) (by decide) s31 x)))).mono
            (by exact le_add_of_le _ (by decide)), hpost⟩
  · rw [ite_eq_right hb] at s26
    obtain ⟨o, x, hpost⟩ := rel (hk.trans k26) (by rw [e3]; exact h3) (by rw [e4]; exact h4)
      (by rw [e23]; exact h23) e8 (by rw [e2]; exact h2)
    exact ⟨o, (ExecWithin.step func_nontrivial_free (N := 8) (by decide) (by decide) s26 x).mono
      (by exact add_arith2 8 270 310 _ (by decide)), hpost⟩

/-- **Block 23** (`g->next == g`?): the bouncing check (block 26) or the release (block 24). -/
theorem from23 (capacity : 16 * sizeClass c.g.sc ≤ c.g.stride) (hall : selfMask c.idx + (c.g.freed ||| c.g.avail) = allMask32 c.g)
    (hsc : c.g.sc < 48) {mm : KernelData} (hm : MidMem c c.H mm) {v : Regs}
    (hk : NKeep c.call.args v) (h3 : Value.get 64 v[3] = c.g.addr)
    (h4 : Value.get 64 v[4] = c.call.rsp - 24) (h23 : Value.get 128 v[23] = pairOf c.g.addr)
    (h0 : Value.get 64 v[0] = BitVec.ofNat 64 c.g.sc) (h2 : Value.get 64 v[2] = BitVec.ofNat 64 c.g.sc)
    (h6 : Value.get 64 v[6] = BitVec.setWidth 64 (selfMask c.idx))
    (h7 : Value.get 64 v[7] = BitVec.setWidth 64 (c.g.freed ||| c.g.avail))
    (h9 : Value.get 64 v[9] = c.g.next) (h10 : Value.get 64 v[10] = BitVec.ofNat 64 c.g.lastIdx)
    (rec : Rec c) :
    ∃ o, ExecWithin image (330 + ntfBound (64 - c.g.sc - 1))
      (atBlock 23 Fn.nontrivial_free.b23 v mm) o ∧ ntfSpec.post c o := by
  obtain ⟨v1, s23, k23, e0, -, e2, e3, e4, e6, e7, -, e9, e10, e23⟩ :=
    b23_step v mm (ga := c.g.addr) (nx := c.g.next) h3 h9
  by_cases hng : c.g.addr = c.g.next
  · rw [ite_eq_left hng] at s23
    obtain ⟨o, x, hpost⟩ := from26 hp he capacity hall hng.symm hm (hk.trans k23) (by rw [e3]; exact h3)
      (by rw [e4]; exact h4) (by rw [e23]; exact h23) (by rw [e0]; exact h0) (by rw [e2]; exact h2)
      (by rw [e6]; exact h6) (by rw [e7]; exact h7) (by rw [e9]; exact h9) (by rw [e10]; exact h10) rec
    exact ⟨o, (ExecWithin.step func_nontrivial_free (N := 8) (by decide) (by decide) s23 x).mono
      (by exact add_arith2 8 310 330 _ (by decide)), hpost⟩
  · rw [ite_eq_right hng] at s23
    obtain ⟨o, x, hpost⟩ := from24 hp he hall hsc (Ne.symm hng) hm (hk.trans k23)
      (by rw [e3]; exact h3) (by rw [e4]; exact h4) (by rw [e23]; exact h23) (by rw [e0]; exact h0)
      (by rw [e2]; exact h2) (by rw [e9]; exact h9) (by rw [e10]; exact h10) rec
    exact ⟨o, (ExecWithin.step func_nontrivial_free (N := 8) (by decide) (by decide) s23 x).mono
      (by exact add_arith2 8 320 330 _ (by decide)), hpost⟩

/-- **The last used slot** (block 14 on): `okay_to_free` and the release, or `a_or`. -/
theorem hall_run (hall : selfMask c.idx + (c.g.freed ||| c.g.avail) = allMask32 c.g)
    {mm : KernelData} (hm : MidMem c c.H mm) {v : Regs}
    (hk : NKeep c.call.args v) (h3 : Value.get 64 v[3] = c.g.addr)
    (h4 : Value.get 64 v[4] = c.call.rsp - 24) (h23 : Value.get 128 v[23] = pairOf c.g.addr)
    (h0 : Value.get 64 v[0] = BitVec.ofNat 64 c.g.sc)
    (h6 : Value.get 64 v[6] = BitVec.setWidth 64 (selfMask c.idx))
    (h7 : Value.get 64 v[7] = BitVec.setWidth 64 (c.g.freed ||| c.g.avail))
    (h8 : Value.get 64 v[8] = BitVec.setWidth 64 (c.g.word.setWidth 8))
    (h1 : Value.get 64 v[1] = BitVec.ofNat 64 c.g.lastIdx)
    (h10 : Value.get 64 v[10] = BitVec.ofNat 64 c.g.lastIdx) (rec : Rec c) :
    ∃ o, ExecWithin image (400 + ntfBound (64 - c.g.sc - 1))
      (atBlock 14 Fn.nontrivial_free.b14 v mm) o ∧ ntfSpec.post c o := by
  have hwf := hp.inv.1
  obtain ⟨hlast, hscOk, hfree, -, h63⟩ := hwf.metaOk c.g hp.hg
  have hsc64 : c.g.sc < 64 := by omega
  have Fm := MetaFacts.of_fields fun f hf => hm.mem.fields f (HeapState.mem_fields_meta hp.hg hf)
  have hfr : c.g.word.toNat / 32 % 2 = 1 := by
    unfold Meta.freeable at hfree; simpa using hfree
  obtain ⟨v1, s14, k14, a0, a1, a2, a3, a4, a6, a7, a9, a10, a23⟩ := b14_step v mm h8 hfr
  obtain ⟨v2, s15, k15, b0, b1, b2, b3, b4, b6, b7, b8, b10, b23, b9⟩ := b15_step v1 mm
    (ga := c.g.addr) (nx := c.g.next) (by rw [a3]; exact h3) (by rw [a0]; exact h0) hsc64
    Fm.next.1 Fm.next.2
  by_cases hbig : 47 < c.g.sc
  · -- class 63: one mapped slot, on no ring
    rw [ite_eq_left hbig] at s15
    have h63' : c.g.sc = 63 := by omega
    have hn : c.g.next = 0 := by
      have hoff : c.g.addr ∉ c.H.rings c.g.sc := fun hr =>
        absurd (hwf.ringClass c.g.sc c.g.addr hr).1 (by omega)
      exact ((hwf.neighbours hp.hg).2 hoff).2
    have hU := (ring_off hwf hp.hg hn).2
    obtain ⟨v3, s37, k37, c0, -, -, c3, c4, -, -, -, -, -, c23⟩ := b37_step v2 mm b9 hn
    obtain ⟨o, x, hpost⟩ := from45 hp he hall (hU ▸ hm) ((hk.trans k14).trans k15 |>.trans k37)
      (by rw [c3, b3, a3]; exact h3) (by rw [c4, b4, a4]; exact h4) (by rw [c23, b23, a23]; exact h23)
      (by rw [c0, b0, a0]; exact h0) rec
    exact ⟨o, (ExecWithin.step func_nontrivial_free (N := 8) (by decide) (by decide) s14
      (ExecWithin.step func_nontrivial_free (N := 8) (by decide) (by decide) s15
        (ExecWithin.step func_nontrivial_free (N := 8) (by decide) (by decide) s37 x))).mono
      (by exact add_arith4 8 8 8 200 400 _ (by decide)), hpost⟩
  rw [ite_eq_right hbig] at s15
  have hsc : c.g.sc < 48 := by omega
  obtain ⟨v3, s16, k16, d0, d1, d3, d4, d6, d7, d8, d9, d10, d23, d2⟩ := b16_step v2 mm
    (ga := c.g.addr) (wd := c.g.word) (k := c.g.lastIdx) (by rw [b3, a3]; exact h3)
    (by rw [b1, a1]; exact h1) hlast Fm.word.1 Fm.word.2
  by_cases hk0 : c.g.lastIdx = 0
  · rw [ite_eq_left hk0] at s16
    obtain ⟨v4, s17, k17, f0, -, f2, f3, f4, f6, f7, -, f9, f10, f23⟩ := b17_step v3 mm d2
    by_cases hm0 : c.g.word.toNat / 4096 = 0
    · rw [ite_eq_left hm0] at s17
      obtain ⟨o, x, hpost⟩ := from35 hp he hall hsc hm
        ((((hk.trans k14).trans k15).trans k16).trans k17)
        (by rw [f3, d3, b3, a3]; exact h3) (by rw [f4, d4, b4, a4]; exact h4)
        (by rw [f23, d23, b23, a23]; exact h23) (by rw [f0, d0, b0, a0]; exact h0)
        (by rw [f9, d9]; exact b9) (by rw [f10, d10, b10, a10]; exact h10) rec
      exact ⟨o, (ExecWithin.step func_nontrivial_free (N := 8) (by decide) (by decide) s14
        (ExecWithin.step func_nontrivial_free (N := 8) (by decide) (by decide) s15
          (ExecWithin.step func_nontrivial_free (N := 8) (by decide) (by decide) s16
            (ExecWithin.step func_nontrivial_free (N := 8) (by decide) (by decide) s17 x)))).mono
        (by exact add_arith5 8 8 8 8 330 400 _ (by decide)), hpost⟩
    · rw [ite_eq_right hm0] at s17
      have hcls := hm.mem.fields _ (HeapState.mem_fields_class (H := c.H) hsc)
      obtain ⟨v5, s18, k18, g0, g3, g4, g6, g7, g9, g10, g23, g2⟩ := b18_step v4 mm (wd := c.g.word)
        (sc := c.g.sc) (by rw [f0, d0, b0, a0]; exact h0) (by rw [f2]; exact d2) hsc hm0 hcls.1 hcls.2
      by_cases hst : 4096 * (c.g.word.toNat / 4096) - 16 < 16 * sizeClass c.g.sc
      · rw [ite_eq_left hst] at s18
        obtain ⟨o, x, hpost⟩ := from19 hp he hall hsc hm
          (((((hk.trans k14).trans k15).trans k16).trans k17).trans k18)
          (by rw [g3, f3, d3, b3, a3]; exact h3) (by rw [g4, f4, d4, b4, a4]; exact h4)
          (by rw [g23, f23, d23, b23, a23]; exact h23) (by rw [g0, f0, d0, b0, a0]; exact h0) g2
          (by rw [g9, f9, d9]; exact b9) (by rw [g10, f10, d10, b10, a10]; exact h10) rec
        exact ⟨o, (ExecWithin.step func_nontrivial_free (N := 8) (by decide) (by decide) s14
          (ExecWithin.step func_nontrivial_free (N := 8) (by decide) (by decide) s15
            (ExecWithin.step func_nontrivial_free (N := 8) (by decide) (by decide) s16
              (ExecWithin.step func_nontrivial_free (N := 8) (by decide) (by decide) s17
                (ExecWithin.step func_nontrivial_free (N := 10) (by decide) (by decide) s18 x))))).mono
          (by exact add_arith6 8 8 8 8 10 320 400 _ (by decide)), hpost⟩
      · rw [ite_eq_right hst] at s18
        have capacity : 16 * sizeClass c.g.sc ≤ c.g.stride := by
          rw [Meta.stride, ite_eq_left ⟨hk0, hm0⟩, Nat.mul_comm c.g.maplen 4096]
          exact Nat.le_of_not_gt hst
        obtain ⟨o, x, hpost⟩ := from23 hp he capacity hall hsc hm
          (((((hk.trans k14).trans k15).trans k16).trans k17).trans k18)
          (by rw [g3, f3, d3, b3, a3]; exact h3) (by rw [g4, f4, d4, b4, a4]; exact h4)
          (by rw [g23, f23, d23, b23, a23]; exact h23) (by rw [g0, f0, d0, b0, a0]; exact h0) g2
          (by rw [g6, f6, d6, b6, a6]; exact h6) (by rw [g7, f7, d7, b7, a7]; exact h7)
          (by rw [g9, f9, d9]; exact b9) (by rw [g10, f10, d10, b10, a10]; exact h10) rec
        exact ⟨o, (ExecWithin.step func_nontrivial_free (N := 8) (by decide) (by decide) s14
          (ExecWithin.step func_nontrivial_free (N := 8) (by decide) (by decide) s15
            (ExecWithin.step func_nontrivial_free (N := 8) (by decide) (by decide) s16
              (ExecWithin.step func_nontrivial_free (N := 8) (by decide) (by decide) s17
                (ExecWithin.step func_nontrivial_free (N := 10) (by decide) (by decide) s18 x))))).mono
          (by exact add_arith6 8 8 8 8 10 330 400 _ (by decide)), hpost⟩
  · rw [ite_eq_right hk0] at s16
    obtain ⟨v4, s21, k21, f0, -, f2, f3, f4, f6, f7, -, f9, f10, f23⟩ := b21_step v3 mm d2
    by_cases hm0 : c.g.word.toNat / 4096 = 0
    · rw [ite_eq_left hm0] at s21
      obtain ⟨o, x, hpost⟩ := from35 hp he hall hsc hm
        ((((hk.trans k14).trans k15).trans k16).trans k21)
        (by rw [f3, d3, b3, a3]; exact h3) (by rw [f4, d4, b4, a4]; exact h4)
        (by rw [f23, d23, b23, a23]; exact h23) (by rw [f0, d0, b0, a0]; exact h0)
        (by rw [f9, d9]; exact b9) (by rw [f10, d10, b10, a10]; exact h10) rec
      exact ⟨o, (ExecWithin.step func_nontrivial_free (N := 8) (by decide) (by decide) s14
        (ExecWithin.step func_nontrivial_free (N := 8) (by decide) (by decide) s15
          (ExecWithin.step func_nontrivial_free (N := 8) (by decide) (by decide) s16
            (ExecWithin.step func_nontrivial_free (N := 8) (by decide) (by decide) s21 x)))).mono
        (by exact add_arith5 8 8 8 8 330 400 _ (by decide)), hpost⟩
    · rw [ite_eq_right hm0] at s21
      obtain ⟨v5, s22, k22, g0, -, g3, g4, g6, g7, -, g9, g10, g23, g2⟩ :=
        b22_step v4 mm (sc := c.g.sc) (by rw [f0, d0, b0, a0]; exact h0) hsc
      have capacity : 16 * sizeClass c.g.sc ≤ c.g.stride := by simp [Meta.stride, hk0]
      obtain ⟨o, x, hpost⟩ := from23 hp he capacity hall hsc hm
        (((((hk.trans k14).trans k15).trans k16).trans k21).trans k22)
        (by rw [g3, f3, d3, b3, a3]; exact h3) (by rw [g4, f4, d4, b4, a4]; exact h4)
        (by rw [g23, f23, d23, b23, a23]; exact h23) (by rw [g0, f0, d0, b0, a0]; exact h0) g2
        (by rw [g6, f6, d6, b6, a6]; exact h6) (by rw [g7, f7, d7, b7, a7]; exact h7)
        (by rw [g9, f9, d9]; exact b9) (by rw [g10, f10, d10, b10, a10]; exact h10) rec
      exact ⟨o, (ExecWithin.step func_nontrivial_free (N := 8) (by decide) (by decide) s14
        (ExecWithin.step func_nontrivial_free (N := 8) (by decide) (by decide) s15
          (ExecWithin.step func_nontrivial_free (N := 8) (by decide) (by decide) s16
            (ExecWithin.step func_nontrivial_free (N := 8) (by decide) (by decide) s21
              (ExecWithin.step func_nontrivial_free (N := 8) (by decide) (by decide) s22 x))))).mono
        (by exact add_arith6 8 8 8 8 8 330 400 _ (by decide)), hpost⟩

end Mid

end Ntf

end ProvableZdr.Mallocng
