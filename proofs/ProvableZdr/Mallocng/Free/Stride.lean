import ProvableZdr.Mallocng.Free.Tail
import ProvableZdr.Mallocng.AllZero
import ProvableZdr.Mallocng.NtfRelease

/-! The stride and reserved-code dispatch in blocks 2–6 of `__libc_free`. -/

namespace ProvableZdr.Mallocng.Free

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word)

set_option maxRecDepth 8192

/-- Values used after the stride calculation. The slot pointer is in R9. -/
def SlotArgs (v : Regs) :=
  (word v 1, word v 3, word v 4, word v 5, word v 6, word v 9, v[14], v[15], v[22], v[39], v[53])

theorem b2_slot (v : Regs) (m : KernelData) {secret g p idx off hdr}
    (view : SlotView m secret g p idx off hdr) (ptr : word v 9 = p) (metaPtr : word v 0 = g.addr) :
    ∃ w, (blk 2 Fn.__libc_free.b2 v m []).blockStep image = .next
        (if g.lastIdx = 0 then blk 3 Fn.__libc_free.b3 w m [] else blk 5 Fn.__libc_free.b5 w m []) ∧
      SlotArgs w = (BitVec.ofNat 64 idx, g.addr, word v 4, BitVec.ofNat 64 idx, hdr.setWidth 64, p,
        v[14], v[15], v[22], v[39], v[53]) ∧ word w 0 = g.addr := by
  have rd : Readable m (g.addr + 32) 1 := view.word64.1.sub (Nat.le_refl _) (by omega)
  simp only [word] at ptr metaPtr
  rw [Thread.blockStep_enter func_free, Fn.__libc_free.b2_eval]
  simp only [ptr, metaPtr, view.hdr3.1, view.hdr3.2, rd, view.word8, AllZero.lastIdx_ne, GetMeta.idx_bits view.idxEq,
    ← show g.lastIdx = g.word.toNat % 32 from rfl, ↓reduceIte]
  by_cases z : g.lastIdx = 0
  all_goals
    simp only [z, decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, ?step, ?_⟩
    case step => free_jump
    exact ⟨congrArg (fun q => (BitVec.ofNat 64 idx, g.addr, word v 4, BitVec.ofNat 64 idx, hdr.setWidth 64, q, v[14], v[15], v[22], v[39], v[53])) ptr, metaPtr⟩

theorem b3_maplen (v : Regs) (m : KernelData) {g : Meta}
    (metaPtr : word v 0 = g.addr) (facts : MetaFacts m g) :
    ∃ w, (blk 3 Fn.__libc_free.b3 v m []).blockStep image = .next
        (if g.maplen = 0 then blk 5 Fn.__libc_free.b5 w m [] else blk 4 Fn.__libc_free.b4 w m []) ∧
      SlotArgs w = SlotArgs v ∧ word w 0 = g.addr := by
  simp only [word] at metaPtr
  rw [Thread.blockStep_enter func_free, Fn.__libc_free.b3_eval]
  simp only [metaPtr, facts.word.1, facts.word.2, AllZero.maplen_cmp,
    ← show g.maplen = g.word.toNat / 4096 from rfl, ↓reduceIte]
  by_cases z : g.maplen = 0
  all_goals
    simp only [z, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, ?step, ?_⟩
    case step => free_jump
    exact ⟨rfl, metaPtr⟩

theorem b4_mapped (v : Regs) (m : KernelData) {g : Meta}
    (metaPtr : word v 0 = g.addr) (facts : MetaFacts m g) (last : g.lastIdx = 0) (mapped : g.maplen ≠ 0) :
    ∃ w, (blk 4 Fn.__libc_free.b4 v m []).blockStep image = .next (blk 6 Fn.__libc_free.b6 w m []) ∧
      SlotArgs w = SlotArgs v ∧ word w 0 = BitVec.ofNat 64 g.stride := by
  simp only [word] at metaPtr
  rw [Thread.blockStep_enter func_free, Fn.__libc_free.b4_eval]
  simp only [metaPtr, facts.word.1, facts.word.2, ↓reduceIte]
  refine ⟨?_, ?step, ?_⟩
  case step => free_jump
  refine ⟨rfl, ?_⟩
  change (g.word &&& 18446744073709547520) - 16 = _
  apply BitVec.eq_of_toNat_eq
  have eq := Ntf.stride_toNat (wd := g.word) mapped
  rw [eq, Meta.stride, ite_eq_left ⟨last, mapped⟩, BitVec.toNat_ofNat]
  unfold Meta.maplen
  have := g.word.isLt
  omega

theorem b5_class (v : Regs) (m : KernelData) {secret g p idx off hdr}
    (view : SlotView m secret g p idx off hdr) (metaPtr : word v 3 = g.addr)
    (cls : g.sc < 48) (table : ¬ (g.lastIdx = 0 ∧ g.maplen ≠ 0)) :
    ∃ w, (blk 5 Fn.__libc_free.b5 v m []).blockStep image = .next (blk 6 Fn.__libc_free.b6 w m []) ∧
      SlotArgs w = SlotArgs v ∧ word w 0 = BitVec.ofNat 64 g.stride := by
  have base : place___libc_free.pc Fn.__libc_free.code 24 + 7 +
      BitVec.signExtend 64 (place___libc_free.rel32 Fn.__libc_free.code 1) = sizeClassesAddr := by decide +kernel
  have rd : Readable m (g.addr + 32) 2 := view.word64.1.sub (Nat.le_refl _) (by omega)
  have index (k : Nat) : BitVec.ofNat 64 k <<< 1 = BitVec.ofNat 64 (2 * k) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega
  obtain ⟨tr, tv⟩ := view.classes g.sc cls
  have size := GetMeta.sizeClass_le g.sc
  unfold Meta.sc at tr tv size
  simp only [word] at metaPtr
  rw [Thread.blockStep_enter func_free, Fn.__libc_free.b5_eval]
  simp only [metaPtr, rd, view.word16, AllZero.sc_bits2,
    base, index, tr, tv, AllZero.cbw_class size, ↓reduceIte]
  refine ⟨?_, ?step, ?_⟩
  case step => free_jump
  exact ⟨rfl, by rw [Meta.stride, ite_eq_right table]; rfl⟩

private theorem headerBits : ∀ h : BitVec 8,
    let x := h.setWidth 64
    ((cmpSpec (x.setWidth 8) 159).CF || (cmpSpec (x.setWidth 8) 159).ZF) = decide (h.toNat / 32 < 5) ∧
    (mergeGPR 8 ((x.setWidth 32).setWidth 8 >>> 5) ((x.setWidth 32).setWidth 64)).setWidth 8 =
      BitVec.ofNat 8 (h.toNat / 32) := by decide +kernel

theorem b6_end (v : Regs) (m : KernelData) {g s n} (geom : SlotGeom g s) (live : s.occ = .user n)
    (facts : MetaFacts m g) (metaPtr : word v 3 = g.addr) (idx : word v 1 = BitVec.ofNat 64 s.idx)
    (hdr : word v 6 = s.hdr.setWidth 64) (stride : word v 0 = BitVec.ofNat 64 g.stride) :
    ∃ w, (blk 6 Fn.__libc_free.b6 v m []).blockStep image = .next
        (if 5 ≤ HeapState.reservedOf g s n then blk 22 Fn.__libc_free.b22 w m [] else blk 7 Fn.__libc_free.b7 w m []) ∧
      (word w 0).setWidth 8 = BitVec.ofNat 8 (min (HeapState.reservedOf g s n) 5) ∧
      TailState w = (word v 1, HeapState.slotEnd g s.idx, word v 3, word v 4, word v 5, word v 9,
        v[14], v[15], v[22], v[39], v[53]) := by
  have ix : s.idx < 32 := by have eq := geom.hdrIdx; omega
  have cast : ((BitVec.ofNat 64 s.idx).setWidth 8).setWidth 64 = BitVec.ofNat 64 s.idx := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  have stride4 : 4 ≤ g.stride := by
    have pos : g.stride ≠ 0 := by intro z; have := geom.inSlot.2; simp [z] at this
    unfold Meta.stride at pos ⊢
    split at pos <;> rename_i test <;> simp [test] <;> omega
  have e : BitVec.ofNat 64 g.stride + g.group + BitVec.ofNat 64 s.idx * BitVec.ofNat 64 g.stride + 12 =
      HeapState.slotEnd g s.idx := by
    unfold HeapState.slotEnd Meta.slotStart Meta.storage
    rw [BitVec.ofNat_mul, BitVec.mul_comm (BitVec.ofNat 64 g.stride) _]
    have cast4 : BitVec.ofNat 64 (g.stride - 4) + 4 = BitVec.ofNat 64 g.stride := by
      change BitVec.ofNat 64 (g.stride - 4) + BitVec.ofNat 64 4 = _
      rw [← BitVec.ofNat_add, Nat.sub_add_cancel stride4]
    bv_omega
  obtain ⟨flag, result⟩ := headerBits s.hdr
  rw [(geom.user n live).2] at flag result
  simp only [word] at metaPtr idx hdr stride
  rw [Thread.blockStep_enter func_free, Fn.__libc_free.b6_eval]
  simp only [metaPtr, idx, hdr, stride, facts.group.1, facts.group.2, cast, e, flag, ↓reduceIte]
  by_cases long : 5 ≤ HeapState.reservedOf g s n
  all_goals
    have test : (min (HeapState.reservedOf g s n) 5 < 5) ↔ ¬ 5 ≤ HeapState.reservedOf g s n := by omega
    simp only [test, long, not_true_eq_false, not_false_eq_true, decide_true, decide_false,
      Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, ?step, ?_⟩
    case step => free_jump
    exact ⟨result, rfl⟩

end ProvableZdr.Mallocng.Free
