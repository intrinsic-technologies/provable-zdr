import ProvableZdr.Mallocng.Free.Entry
import ProvableZdr.Mallocng.View
import ProvableZdr.Llama2c.Img.Evals163
import ProvableZdr.Llama2c.Img.Evals164
import ProvableZdr.Llama2c.Img.Evals165

/-! The tail check in `__libc_free`. A short tail uses the header byte directly.
For a long tail the allocator reloads its length from the dword at `end - 4`. -/

namespace ProvableZdr.Mallocng.Free

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word StepsLe)

set_option maxRecDepth 8192

/-- Registers used after validating the tail, including the still-live caller state. -/
def TailState (v : Regs) :=
  (word v 1, word v 2, word v 3, word v 4, word v 5, word v 9, v[14], v[15], v[22], v[39], v[53])

/-- The group invariant puts a zero at the end of every slot. -/
theorem end_check {E H m g s} (inv : HeapInv E m H) (member : g ∈ H.metas)
    (geom : SlotGeom g s) :
    Readable m (HeapState.slotEnd g s.idx) 1 ∧ memLoad m (HeapState.slotEnd g s.idx) 8 = 0 := by
  have stride : 4 ≤ g.stride := by
    have pos : g.stride ≠ 0 := by
      intro z
      have := geom.inSlot.2
      simp [z] at this
    unfold Meta.stride at pos ⊢
    split at pos <;> rename_i test <;> simp [test] <;> omega
  have next : HeapState.slotEnd g s.idx = g.slotStart (s.idx + 1) - 4 := by
    unfold HeapState.slotEnd Meta.slotStart
    have cast : BitVec.ofNat 64 (g.stride - 4) + 4 = BitVec.ofNat 64 g.stride := by
      change BitVec.ofNat 64 (g.stride - 4) + BitVec.ofNat 64 4 = _
      rw [← BitVec.ofNat_add, Nat.sub_add_cancel stride]
    rw [Nat.mul_add_one, BitVec.ofNat_add]
    bv_omega
  have field : (⟨g.slotStart (s.idx + 1) - 4, 1, 0⟩ : Field) ∈ HeapState.groupFieldsOf g :=
    List.mem_append_right _ (List.mem_map.mpr ⟨s.idx + 1,
      List.mem_range.mpr (by have := geom.idxLe; omega), rfl⟩)
  rw [next]
  exact inv.2.1.fields _ (HeapState.mem_fields_group member field)

structure TailChecks (m : KernelData) (e : BitVec 64) (n : Nat) : Prop where
  endByte : Readable m e 1 ∧ memLoad m e 8 = 0
  padding : Readable m (e - BitVec.ofNat 64 n) 1 ∧ memLoad m (e - BitVec.ofNat 64 n) 8 = 0
  longTail : 5 ≤ n → Readable m (e - 4) 4 ∧ (memLoad m (e - 4) 32).toNat = n ∧
    Readable m (e - 5) 1 ∧ memLoad m (e - 5) 8 = 0

theorem tailChecks {E H m g s n} (inv : HeapInv E m H) (member : g ∈ H.metas)
    (slot : s ∈ H.slots) (owner : s.owner = g.addr) (geom : SlotGeom g s) (live : s.occ = .user n) :
    TailChecks m (HeapState.slotEnd g s.idx) (HeapState.reservedOf g s n) := by
  let e := HeapState.slotEnd g s.idx
  let r := HeapState.reservedOf g s n
  have tail (f : Field) (h : f ∈ HeapState.tailFieldsOf g s) := inv.2.1.fields f
    (List.mem_append_right _ (List.mem_flatMap.mpr ⟨g, member, List.mem_flatMap.mpr
      ⟨s, List.mem_filter.mpr ⟨slot, beq_iff_eq.mpr owner⟩, h⟩⟩))
  have z := end_check inv member geom
  refine ⟨z, ?_, ?_⟩
  · by_cases zero : r = 0
    · change Readable m (e - BitVec.ofNat 64 r) 1 ∧ memLoad m (e - BitVec.ofNat 64 r) 8 = 0
      simpa [zero, e] using z
    · exact tail ⟨e - BitVec.ofNat 64 r, 1, 0⟩ (by
        change HeapState.reservedOf g s n ≠ 0 at zero
        simp [HeapState.tailFieldsOf, live, zero, e, r])
  · intro long
    change 5 ≤ r at long
    have dword := tail ⟨e - 4, 4, BitVec.ofNat 64 r⟩ (by
      unfold HeapState.tailFieldsOf; rw [live]; change _ ∈ _ ++ (if 5 ≤ r then _ else _)
      rw [ite_eq_left long]; exact List.mem_append_right _ List.mem_cons_self)
    have guard := tail ⟨e - 5, 1, 0⟩ (by
      unfold HeapState.tailFieldsOf; rw [live]; change _ ∈ _ ++ (if 5 ≤ r then _ else _)
      rw [ite_eq_left long]; exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
    refine ⟨dword.1, ?_, guard⟩
    have load : memLoad m (e - 4) 32 = BitVec.ofNat 32 r := dword.2.trans (by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat])
    rw [load]; exact geom.reservedDword live

/-- Block 7 zero-extends the short reserved count. -/
theorem b7_step (v : Regs) (m : KernelData) :
    ∃ w, (blk 7 Fn.__libc_free.b7 v m []).blockStep image = .next (blk 8 Fn.__libc_free.b8 w m []) ∧
      TailState w = TailState v ∧ word w 0 = ((word v 0).setWidth 8).setWidth 64 := by
  rw [Thread.blockStep_enter func_free, Fn.__libc_free.b7_eval]
  refine ⟨?_, ?step, ?_⟩
  case step => free_jump
  exact ⟨rfl, rfl⟩

theorem b8_step (v : Regs) (m : KernelData)
    (bound : (word v 0).toNat ≤ (word v 2 - word v 9).toNat) :
    ∃ w, (blk 8 Fn.__libc_free.b8 v m []).blockStep image = .next (blk 10 Fn.__libc_free.b10 w m []) ∧
      TailState w = TailState v ∧ w[0] = v[0] := by
  simp only [word] at bound
  rw [Thread.blockStep_enter func_free, Fn.__libc_free.b8_eval]
  simp only [X86Proofs.Refine.cmpSpec_CF, decide_eq_false (Nat.not_lt_of_ge bound), Bool.not_false, ↓reduceIte]
  refine ⟨?_, ?step, ?_⟩
  case step => free_jump
  exact ⟨rfl, rfl⟩

theorem b10_step (v : Regs) (m : KernelData) (rd : Readable m (word v 2 - word v 0) 1)
    (zero : memLoad m (word v 2 - word v 0) 8 = 0) :
    ∃ w, (blk 10 Fn.__libc_free.b10 v m []).blockStep image = .next (blk 12 Fn.__libc_free.b12 w m []) ∧
      TailState w = TailState v := by
  simp only [word] at rd zero
  rw [Thread.blockStep_enter func_free, Fn.__libc_free.b10_eval]
  simp only [rd, zero, cmpSpec_ZF, beq_self_eq_true, ↓reduceIte]
  refine ⟨?_, ?step, ?_⟩
  case step => free_jump
  rfl

theorem b12_step (v : Regs) (m : KernelData) (rd : Readable m (word v 2) 1)
    (zero : memLoad m (word v 2) 8 = 0) :
    ∃ w, (blk 12 Fn.__libc_free.b12 v m []).blockStep image = .next (blk 14 Fn.__libc_free.b14 w m []) ∧
      TailState w = TailState v := by
  simp only [word] at rd zero
  rw [Thread.blockStep_enter func_free, Fn.__libc_free.b12_eval]
  simp only [rd, zero, cmpSpec_ZF, beq_self_eq_true, ↓reduceIte]
  refine ⟨?_, ?step, ?_⟩
  case step => free_jump
  rfl

theorem b22_step (v : Regs) (m : KernelData) (code : (word v 0).setWidth 8 = 5) :
    ∃ w, (blk 22 Fn.__libc_free.b22 v m []).blockStep image = .next (blk 24 Fn.__libc_free.b24 w m []) ∧
      TailState w = TailState v := by
  simp only [word] at code
  rw [Thread.blockStep_enter func_free, Fn.__libc_free.b22_eval]
  simp only [code, cmpSpec_ZF, beq_self_eq_true, ↓reduceIte]
  refine ⟨?_, ?step, ?_⟩
  case step => free_jump
  rfl

theorem b24_step (v : Regs) (m : KernelData) (rd : Readable m (word v 2 - 4) 4)
    (long : 5 ≤ (memLoad m (word v 2 - 4) 32).toNat) :
    ∃ w, (blk 24 Fn.__libc_free.b24 v m []).blockStep image = .next (blk 26 Fn.__libc_free.b26 w m []) ∧
      TailState w = TailState v ∧ word w 0 = (memLoad m (word v 2 - 4) 32).setWidth 64 := by
  let x := (memLoad m (Value.get 64 v[2] - 4) 32).setWidth 64
  have gt : 4 < x.toNat := by
    simp only [x, BitVec.toNat_setWidth]
    have := (memLoad m (word v 2 - 4) 32).isLt
    unfold word at long this; omega
  have ne : x ≠ 4 := by intro h; rw [h] at gt; contradiction
  have cf : ¬ x.toNat < (4 : BitVec 64).toNat := by change ¬ x.toNat < 4; omega
  dsimp only [x] at cf ne
  simp only [word] at rd
  rw [Thread.blockStep_enter func_free, Fn.__libc_free.b24_eval]
  simp only [rd, X86Proofs.Refine.cmpSpec_CF, cmpSpec_ZF, decide_eq_false cf,
    beq_eq_false_iff_ne.mpr ne, Bool.or_self, Bool.not_false, ↓reduceIte]
  refine ⟨?_, ?step, ?_⟩
  case step => free_jump
  exact ⟨rfl, rfl⟩

theorem b26_step (v : Regs) (m : KernelData) (rd : Readable m (word v 2 - 5) 1)
    (zero : memLoad m (word v 2 - 5) 8 = 0) :
    ∃ w, (blk 26 Fn.__libc_free.b26 v m []).blockStep image = .next (blk 8 Fn.__libc_free.b8 w m []) ∧
      TailState w = TailState v ∧ w[0] = v[0] := by
  simp only [word] at rd zero
  rw [Thread.blockStep_enter func_free, Fn.__libc_free.b26_eval]
  simp only [rd, zero, cmpSpec_ZF, beq_self_eq_true, ↓reduceIte]
  refine ⟨?_, ?step, ?_⟩
  case step => free_jump
  exact ⟨rfl, rfl⟩

end ProvableZdr.Mallocng.Free
