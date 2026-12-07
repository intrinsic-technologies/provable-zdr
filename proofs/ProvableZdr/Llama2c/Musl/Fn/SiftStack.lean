import ProvableZdr.Llama2c.Musl.Fn.SiftFrame

namespace ProvableZdr.Llama2c.Sift
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img SortTree StackWords

def SiftCall.bottom (c : SiftCall) := c.rsp - 1328

/-- The deepest callee is cycle at RSP−1024 with 304 bytes of scratch below it. -/
structure Stack (c : SiftCall) : Prop where
  low : 1328 ≤ c.rsp.toNat
  read : Readable c.mem c.bottom 1336
  write : Writable code c.mem c.bottom 1328
  injective : AllInjective c.mem

theorem Stack.bottomNat {c} (s : Stack c) : c.bottom.toNat = c.rsp.toNat - 1328 :=
  rsp_sub_toNat s.low

theorem Stack.slotNat {c} (s : Stack c) (i : Slot) :
    (slot c.toCall i).toNat = c.rsp.toNat-8*i.val :=
  rsp_sub_toNat (by have := i.isLt; have := s.low; omega)

theorem Stack.slotInside {c} (s : Stack c) (i : Slot) :
    c.bottom.toNat ≤ (slot c.toCall i).toNat ∧ (slot c.toCall i).toNat + 8 ≤ c.bottom.toNat + 1336 := by
  rw [s.bottomNat, s.slotNat]
  have := i.isLt; have := s.low; omega

theorem Stack.room {c} (s : Stack c) : Room 166 c.toCall := by
  have read (i : Slot) := s.read.sub (s.slotInside i).1 (s.slotInside i).2
  refine ⟨read, ?_, ?_⟩
  · intro i nonzero
    apply s.write.sub (s.slotInside i).1
    have ne : i.val ≠ 0 := fun h => nonzero (Fin.ext h)
    rw [s.slotNat, s.bottomNat]
    have := i.isLt; have := s.low; omega
  · intro i j ne
    apply s.injective.apart (read i).1 (read j).1
    change (slot c.toCall i).toNat + 8 ≤ (slot c.toCall j).toNat ∨ _
    simp only [s.slotNat]
    have different : i.val ≠ j.val := fun e => ne (Fin.ext e)
    have := i.isLt; have := j.isLt; have := s.low
    omega

def scratchIndex : Scratch → Slot
  | .pc => 128
  | .path i => ⟨121-i.val,by omega⟩

theorem scratchIndex_inj : Function.Injective scratchIndex := by
  intro a b eq
  have val := congrArg Fin.val eq
  cases a with
  | pc => cases b with
    | pc => rfl
    | path j => change 128 = 121-j.val at val; omega
  | path i => cases b with
    | pc => change 121-i.val = 128 at val; omega
    | path j =>
      change 121-i.val = 121-j.val at val
      have := i.isLt; have := j.isLt
      exact congrArg Scratch.path (Fin.ext (by omega))

theorem scratch_slot (c : SiftCall) (s : Scratch) :
    c.table.scratch s = slot c.toCall (scratchIndex s) := by
  cases s with
  | pc => change c.rsp-1016-8 = c.rsp-1024; bv_omega
  | path i =>
    have eq : 8*i.val + 8*(121-i.val) + 48 = 1016 := by have := i.isLt; omega
    have scale := congrArg (BitVec.ofNat 64) eq
    rw [BitVec.ofNat_add, BitVec.ofNat_add, BitVec.ofNat_mul] at scale
    change c.rsp-1016+48 + (BitVec.ofNat 64 i.val <<< 3) = c.rsp-BitVec.ofNat 64 (8*(121-i.val))
    rw [BitVec.shiftLeft_eq_mul_twoPow, BitVec.mul_comm]
    change (8 : BitVec 64) * BitVec.ofNat 64 i.val + BitVec.ofNat 64 (8*(121-i.val)) + 48 = 1016 at scale
    change c.rsp-1016+48 + 8*BitVec.ofNat 64 i.val = _
    bv_omega

/-- Numbers of scratch slots are disjoint from static locals and the six saved ABI words. -/
theorem scratch_index_bounds (s : Scratch) :
    (scratchIndex s).val = 128 ∨ (100 ≤ (scratchIndex s).val ∧ (scratchIndex s).val ≤ 121) := by
  cases s with
  | pc => exact Or.inl rfl
  | path i => right; change 100 ≤ 121-i.val ∧ 121-i.val ≤ 121; have := i.isLt; omega

theorem Stack.away {c : SiftCall} (stk : Stack c) {p : BitVec 64} {n : Nat}
    (apart : Apart c.mem p n c.bottom 1336) (i : Slot) :
    Apart c.mem p n (slot c.toCall i) 8 :=
  apart.sub stk.read.1 (stk.slotInside i).1 (stk.slotInside i).2

theorem SiftCall.enter_kept (c : SiftCall) :
    KeptBytes c.mem c.entryMem (ranges c.toCall (c.spills ++ c.locals)) := save_kept ..

theorem SiftCall.range_slot (c : SiftCall) {r : Range} (h : r ∈ ranges c.toCall (c.spills ++ c.locals)) :
    ∃ i : Slot, r = (slot c.toCall i,8) := by
  obtain ⟨⟨i,x⟩, _, eq⟩ := List.mem_map.mp h
  exact ⟨i, eq.symm⟩

end ProvableZdr.Llama2c.Sift
