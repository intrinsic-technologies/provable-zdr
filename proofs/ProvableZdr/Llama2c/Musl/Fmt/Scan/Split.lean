import ProvableZdr.Llama2c.Musl.Fmt.Scan.Mem

/-! A 128-bit store is the store of its low quadword followed by the store of its
high quadword eight bytes on (`movups` over two adjacent FILE fields). -/

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c ProvableZdr.Llama2c.Img

namespace ProvableZdr.Llama2c.Musl.Fmt.Scan

private theorem byteLow (v : BitVec 128) (i : Nat) (hi : i < 8) :
    UInt8.ofNat (v.toNat >>> (8 * i)) = UInt8.ofNat ((v.setWidth 64).toNat >>> (8 * i)) := by
  apply UInt8.toNat_inj.mp
  simp only [UInt8.toNat_ofNat', BitVec.toNat_setWidth, Nat.shiftRight_eq_div_pow]
  have h := v.isLt
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Nat.reducePow, Nat.reduceMul] <;> omega

private theorem byteHigh (v : BitVec 128) (j : Nat) (hj : j < 8) :
    UInt8.ofNat (v.toNat >>> (8 * (8 + j))) = UInt8.ofNat ((v.extractLsb' 64 64).toNat >>> (8 * j)) := by
  apply UInt8.toNat_inj.mp
  simp only [UInt8.toNat_ofNat', BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  have h := v.isLt
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] <;> omega

theorem foldl_congr' {α β : Type} {f g : α → β → α} : ∀ {l : List β} {init : α},
    (∀ x ∈ l, ∀ acc, f acc x = g acc x) → l.foldl f init = l.foldl g init
  | [], _, _ => rfl
  | x :: xs, init, h => by
    simp only [List.foldl_cons]
    rw [h x List.mem_cons_self init]
    exact foldl_congr' (fun y hy acc => h y (List.mem_cons_of_mem _ hy) acc)

theorem memStore_split128 {σ : Type} [PhysicalMemory σ] (m : σ) (a : BitVec 64) (v : BitVec 128) :
    memStore m a v = memStore (memStore m a (v.setWidth 64)) (a + 8) (v.extractLsb' 64 64) := by
  unfold memStore
  have r16 : List.range (128 / 8) = List.range 8 ++ (List.range 8).map (8 + ·) := by decide
  have r8 : List.range (64 / 8) = List.range 8 := rfl
  rw [r16, r8, List.foldl_append, List.foldl_map]
  have inner : (List.range 8).foldl
      (fun m i => PhysicalMemory.write m (a + BitVec.ofNat 64 i) (UInt8.ofNat (v.toNat >>> (8 * i)))) m =
      (List.range 8).foldl (fun m i => PhysicalMemory.write m (a + BitVec.ofNat 64 i)
        (UInt8.ofNat ((v.setWidth 64).toNat >>> (8 * i)))) m :=
    foldl_congr' (fun x hx acc => by rw [byteLow v x (List.mem_range.mp hx)])
  rw [inner]
  apply foldl_congr'
  intro j hj acc
  have e : a + BitVec.ofNat 64 (8 + j) = a + 8 + BitVec.ofNat 64 j := by
    rw [BitVec.ofNat_add, BitVec.add_assoc]; rfl
  rw [byteHigh v j (List.mem_range.mp hj), e]

end ProvableZdr.Llama2c.Musl.Fmt.Scan

namespace ProvableZdr.Llama2c.Musl.Fmt.Scan

private theorem movd_lane (x : BitVec 64) : lane 64 (movdSpec 64 128 x) 0 = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp [lane, movdSpec, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hj]
  omega

/-- The low quadword of `punpcklqdq` of two `movq` loads. -/
theorem punpck_lo (x y : BitVec 64) : (punpcklSpec 64 (movdSpec 64 128 x) (movdSpec 64 128 y)).setWidth 64 = x := by
  have h := lane_ofLanes (n := 128) (w := 64)
    (fun i => if i % 2 = 0 then lane 64 (movdSpec 64 128 x) (i / 2) else lane 64 (movdSpec 64 128 y) (i / 2))
    0 (by decide)
  simp only [Nat.zero_mod, Nat.zero_div, if_true, movd_lane] at h
  have e : (punpcklSpec 64 (movdSpec 64 128 x) (movdSpec 64 128 y)).setWidth 64 =
      lane 64 (punpcklSpec 64 (movdSpec 64 128 x) (movdSpec 64 128 y)) 0 := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; simp [lane, BitVec.getLsbD_setWidth, hj]
  rw [e]; exact h

/-- The high quadword. -/
theorem punpck_hi (x y : BitVec 64) :
    (punpcklSpec 64 (movdSpec 64 128 x) (movdSpec 64 128 y)).extractLsb' 64 64 = y := by
  have h := lane_ofLanes (n := 128) (w := 64)
    (fun i => if i % 2 = 0 then lane 64 (movdSpec 64 128 x) (i / 2) else lane 64 (movdSpec 64 128 y) (i / 2))
    1 (by decide)
  simp only [show 1 % 2 = 1 from rfl, show 1 / 2 = 0 from rfl, movd_lane] at h
  exact h

theorem zero_lo : (0#128).setWidth 64 = 0#64 := by decide
theorem zero_hi : (0#128).extractLsb' 64 64 = 0#64 := by decide

end ProvableZdr.Llama2c.Musl.Fmt.Scan
