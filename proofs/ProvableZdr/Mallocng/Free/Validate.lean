import ProvableZdr.Mallocng.Free.Stride

/-! From the end of the stride calculation to the first header store. -/

namespace ProvableZdr.Mallocng.Free

open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs StepsLe word)

private theorem reserved_bound (e p : BitVec 64) (n : Nat) :
    e.toNat - p.toNat - n ≤ (e - p).toNat := by
  by_cases le : p ≤ e
  · rw [BitVec.toNat_sub_of_le le]; omega
  · have := BitVec.not_le.mp le
    change e.toNat < p.toNat at this
    omega

/-- The bound and both sentinel-byte tests, shared by both encodings. -/
theorem check_sentinels (v : Regs) (m : KernelData) {g s n}
    (checks : TailChecks m (HeapState.slotEnd g s.idx) (HeapState.reservedOf g s n))
    (endReg : word v 2 = HeapState.slotEnd g s.idx) (ptr : word v 9 = s.ptr)
    (count : word v 0 = BitVec.ofNat 64 (HeapState.reservedOf g s n)) :
    ∃ w, StepsLe image 10 (blk 8 Fn.__libc_free.b8 v m []) (blk 14 Fn.__libc_free.b14 w m []) ∧
      TailState w = TailState v := by
  have bound : (word v 0).toNat ≤ (word v 2 - word v 9).toNat := by
    rw [count, endReg, ptr]
    exact Nat.le_trans (Nat.mod_le _ _) (reserved_bound _ _ n)
  obtain ⟨v10, s8, f8, r0⟩ := b8_step v m bound
  have e10 : word v10 2 = HeapState.slotEnd g s.idx := (congrArg (fun q => q.2.1) f8).trans endReg
  have c10 : word v10 0 = BitVec.ofNat 64 (HeapState.reservedOf g s n) :=
    (congrArg (Value.get 64) r0).trans count
  obtain ⟨v12, s10, f10⟩ := b10_step v10 m (e10 ▸ c10 ▸ checks.padding.1) (e10 ▸ c10 ▸ checks.padding.2)
  have e12 : word v12 2 = HeapState.slotEnd g s.idx := (congrArg (fun q => q.2.1) f10).trans e10
  obtain ⟨w, s12, f12⟩ := b12_step v12 m (e12 ▸ checks.endByte.1) (e12 ▸ checks.endByte.2)
  exact ⟨w, ((StepsLe.blockAt func_free s8 (n := 4) (by decide)).trans
    ((StepsLe.blockAt func_free s10 (n := 4) (by decide)).trans (StepsLe.blockAt func_free s12 (n := 2) (by decide)))).mono
    (by decide), f12.trans (f10.trans f8)⟩

/-- Both encodings reach the same header-invalidating block with the same slot registers. -/
theorem tail_run (v : Regs) (m : KernelData) {g s n}
    (checks : TailChecks m (HeapState.slotEnd g s.idx) (HeapState.reservedOf g s n))
    (endReg : word v 2 = HeapState.slotEnd g s.idx) (ptr : word v 9 = s.ptr)
    (code : (word v 0).setWidth 8 = BitVec.ofNat 8 (min (HeapState.reservedOf g s n) 5)) :
    ∃ w, StepsLe image 20 (if 5 ≤ HeapState.reservedOf g s n then blk 22 Fn.__libc_free.b22 v m [] else
        blk 7 Fn.__libc_free.b7 v m []) (blk 14 Fn.__libc_free.b14 w m []) ∧ TailState w = TailState v := by
  let r := HeapState.reservedOf g s n
  change (word v 0).setWidth 8 = BitVec.ofNat 8 (min r 5) at code
  by_cases long : 5 ≤ r
  · rw [ite_eq_left long]
    rw [Nat.min_eq_right long] at code
    obtain ⟨v24, s22, f22⟩ := b22_step v m code
    have e24 : word v24 2 = HeapState.slotEnd g s.idx := (congrArg (fun q => q.2.1) f22).trans endReg
    obtain ⟨rd, val, zeroRead, zero⟩ := checks.longTail long
    obtain ⟨v26, s24, f24, value⟩ := b24_step v24 m (e24 ▸ rd) (by rw [e24, val]; exact long)
    have e26 : word v26 2 = HeapState.slotEnd g s.idx := (congrArg (fun q => q.2.1) f24).trans e24
    obtain ⟨v8, s26, f26, r0⟩ := b26_step v26 m (e26 ▸ zeroRead) (e26 ▸ zero)
    have f := f26.trans (f24.trans f22)
    have c8 : word v8 0 = BitVec.ofNat 64 r := by
      rw [show word v8 0 = word v26 0 from congrArg (Value.get 64) r0, value, e24]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, val, r]
    obtain ⟨w, endPath, fend⟩ := check_sentinels v8 m checks ((congrArg (fun q => q.2.1) f).trans endReg)
      ((congrArg (fun q => q.2.2.2.2.2.1) f).trans ptr) c8
    exact ⟨w, ((StepsLe.blockAt func_free s22 (n := 2) (by decide)).trans
      ((StepsLe.blockAt func_free s24 (n := 3) (by decide)).trans ((StepsLe.blockAt func_free s26 (n := 2) (by decide)).trans endPath))).mono
      (by decide), fend.trans f⟩
  · rw [ite_eq_right long]
    rw [Nat.min_eq_left (by omega)] at code
    obtain ⟨v8, s7, f, value⟩ := b7_step v m
    have c8 : word v8 0 = BitVec.ofNat 64 r := by
      rw [value, code]; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
    obtain ⟨w, endPath, fend⟩ := check_sentinels v8 m checks ((congrArg (fun q => q.2.1) f).trans endReg)
      ((congrArg (fun q => q.2.2.2.2.2.1) f).trans ptr) c8
    exact ⟨w, ((StepsLe.blockAt func_free s7 (n := 1) (by decide)).trans endPath).mono (by decide), fend.trans f⟩

end ProvableZdr.Mallocng.Free
