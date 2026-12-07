import ProvableZdr.Llama2c.Basic.Common

/-! A contiguous byte range that is readable, writable and physically injective.
`Stdio.FileAccess` is the 232-byte FILE instance; this is the same shape at any
size, for stack frames on the formatting paths. -/

namespace ProvableZdr.Llama2c.Musl.Fmt
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

structure Region (k : KernelData) (p : BitVec 64) (n : Nat) : Prop where
  read : Readable k p n
  write : Writable code k p n
  injective : Injective k (fun a => p.toNat ≤ a ∧ a < p.toNat + n)

namespace Region

variable {k : KernelData} {p : BitVec 64} {n : Nat}

theorem low (f : Region k p n) : p.toNat + n ≤ Memory.userLimit := f.read.1

theorem readAt (f : Region k p n) (off len : Nat) (bound : off + len ≤ n) (nz : 0 < len) :
    Readable k (p + BitVec.ofNat 64 off) len := by
  have atOff := toNat_add_ofNat f.read.1 (show off < n by omega)
  apply f.read.sub <;> omega

theorem writeAt (f : Region k p n) (off len : Nat) (bound : off + len ≤ n) (nz : 0 < len) :
    Writable code k (p + BitVec.ofNat 64 off) len := by
  have atOff := toNat_add_ofNat f.read.1 (show off < n by omega)
  apply f.write.sub <;> omega

theorem apartAt (f : Region k p n) (a la b lb : Nat) (ha : a + la ≤ n) (hb : b + lb ≤ n)
    (hn : 0 < la) (hm : 0 < lb) (disjoint : a + la ≤ b ∨ b + lb ≤ a) :
    Apart k (p + BitVec.ofNat 64 a) la (p + BitVec.ofNat 64 b) lb := by
  have addrA := toNat_add_ofNat f.read.1 (show a < n by omega)
  have addrB := toNat_add_ofNat f.read.1 (show b < n by omega)
  have low := f.read.1
  apply f.injective.apart <;> intros <;> omega

/-- A part of a range apart from the whole region. -/
theorem apartOut (f : Region k p n) {x : BitVec 64} {len : Nat} (frame : Apart k x len p n)
    (off m : Nat) (ho : off + m ≤ n) (hm : 0 < m) :
    Apart k x len (p + BitVec.ofNat 64 off) m := by
  have addr := toNat_add_ofNat f.read.1 (show off < n by omega)
  apply frame.sub f.read.1 <;> omega

theorem ofSpace {k' : KernelData} (h : Memory.space k' = Memory.space k) (f : Region k p n) :
    Region k' p n :=
  ⟨⟨f.read.1, Accessible.of_space' h f.read.2⟩,
    ⟨f.write.1, Accessible.of_space' h f.write.2.1, fun x hx => Apart.of_space' h (f.write.2.2 x hx)⟩,
    by unfold Injective at *; rw [h]; exact f.injective⟩

theorem store (f : Region k p n) (b : BitVec 64) {w : Nat} (v : BitVec w) :
    Region (memStore k b v) p n := f.ofSpace (space_memStore k b v)

/-- A word stored inside the region reads back. -/
theorem load_store_self (f : Region k p n) (off : Nat) {w : Nat} (hw : w % 8 = 0) (h128 : w ≤ 128)
    (bound : off + w / 8 ≤ n) (nz : 0 < w / 8) (v : BitVec w) :
    memLoad (memStore k (p + BitVec.ofNat 64 off) v) (p + BitVec.ofNat 64 off) w = v :=
  memLoad_memStore_kernel code k _ hw h128 v (f.writeAt off (w / 8) bound nz)

/-- A load inside the region apart from a store inside it. -/
theorem load_store_apart (f : Region k p n) (a b : Nat) {w r : Nat} (v : BitVec w)
    (ha : a + r / 8 ≤ n) (hb : b + w / 8 ≤ n) (hr : 0 < r / 8) (hw : 0 < w / 8)
    (disjoint : a + r / 8 ≤ b ∨ b + w / 8 ≤ a) :
    memLoad (memStore k (p + BitVec.ofNat 64 b) v) (p + BitVec.ofNat 64 a) r =
      memLoad k (p + BitVec.ofNat 64 a) r :=
  memLoad_memStore_apart_kernel k v (f.readAt a (r / 8) ha hr).1
    (f.apartAt a (r / 8) b (w / 8) ha hb hr hw disjoint)

/-- A region ending at most `n` bytes above `r - j` does not wrap below zero. -/
theorem base_toNat {r : BitVec 64} {j : Nat} (f : Region k (r - BitVec.ofNat 64 j) n) (hj : j < 2 ^ 47) :
    j ≤ r.toNat ∧ (r - BitVec.ofNat 64 j).toNat = r.toNat - j := by
  have h := f.read.1
  have ul : Memory.userLimit = 2 ^ 47 := rfl
  rw [ul] at h
  have hr := r.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega)] at h ⊢
  by_cases hle : j ≤ r.toNat
  · refine ⟨hle, ?_⟩
    rw [show 2 ^ 64 - j + r.toNat = 2 ^ 64 + (r.toNat - j) by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega)]
  · exfalso
    rw [Nat.mod_eq_of_lt (by omega)] at h
    omega

/-- An address `k` bytes below `r` as an offset from the base `r - j`. -/
theorem sub_as_offset {r : BitVec 64} {j k : Nat} (hk : k ≤ j) (hj : j < 2 ^ 47) (low : j ≤ r.toNat) :
    r - BitVec.ofNat 64 k = (r - BitVec.ofNat 64 j) + BitVec.ofNat 64 (j - k) := by
  apply BitVec.eq_of_toNat_eq
  have hr := r.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show j - k < 2 ^ 64 by omega),
    show 2 ^ 64 - k + r.toNat = 2 ^ 64 + (r.toNat - k) by omega,
    show 2 ^ 64 - j + r.toNat = 2 ^ 64 + (r.toNat - j) by omega, Nat.add_mod_left, Nat.add_mod_left,
    Nat.mod_eq_of_lt (show r.toNat - j < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show r.toNat - k < 2 ^ 64 by omega)]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

end Region

/-- A load apart from a store, for any two ranges whose bytes are apart. -/
theorem load_store_apart' {k : KernelData} {a b : BitVec 64} {w r : Nat} (v : BitVec w)
    (ha : Readable k a (r / 8)) (hap : Apart k a (r / 8) b (w / 8)) :
    memLoad (memStore k b v) a r = memLoad k a r :=
  memLoad_memStore_apart_kernel k v ha.1 hap

end ProvableZdr.Llama2c.Musl.Fmt

namespace ProvableZdr.Llama2c.Musl.Fmt.Region
open X86 X86.Machine X86Proofs LinuxUser LinuxUserProofs Img

variable {k₀ k : KernelData} {p : BitVec 64} {n : Nat}

/-- A load inside a region past a store inside it at a disjoint offset, in any
memory with the region's address space (`simp` discharges the side goals). -/
theorem skip (f : Region k₀ p n) {a b w r : Nat} (v : BitVec w)
    (hs : Memory.space k = Memory.space k₀)
    (h : a + r / 8 ≤ n ∧ b + w / 8 ≤ n ∧ 0 < r / 8 ∧ 0 < w / 8 ∧ (a + r / 8 ≤ b ∨ b + w / 8 ≤ a)) :
    memLoad (memStore k (p + BitVec.ofNat 64 b) v) (p + BitVec.ofNat 64 a) r =
      memLoad k (p + BitVec.ofNat 64 a) r :=
  (f.ofSpace hs).load_store_apart a b v h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

/-- A sub-range of a region. -/
theorem sub (f : Region k₀ p n) (off len : Nat) (h : off + len ≤ n) (nz : 0 < len) :
    Region k₀ (p + BitVec.ofNat 64 off) len := by
  have addr := toNat_add_ofNat f.read.1 (show off < n by omega)
  refine ⟨f.readAt off len h nz, f.writeAt off len h nz, ?_⟩
  intro x y hx hy
  apply f.injective <;> omega

/-- `skip` for a store at the region's base. -/
theorem skip0 (f : Region k₀ p n) {a w r : Nat} (v : BitVec w)
    (hs : Memory.space k = Memory.space k₀)
    (h : a + r / 8 ≤ n ∧ w / 8 ≤ n ∧ 0 < r / 8 ∧ 0 < w / 8 ∧ (a + r / 8 ≤ 0 ∨ w / 8 ≤ a)) :
    memLoad (memStore k p v) (p + BitVec.ofNat 64 a) r = memLoad k (p + BitVec.ofNat 64 a) r := by
  have := (f.ofSpace hs).load_store_apart a 0 v h.1 (by simpa using h.2.1) h.2.2.1 h.2.2.2.1
    (by simpa using h.2.2.2.2)
  rwa [BitVec.add_zero] at this

/-- A word stored inside a region reads back, in any memory with its space. -/
theorem hit (f : Region k₀ p n) {a w : Nat} (v : BitVec w) (hs : Memory.space k = Memory.space k₀)
    (h : w % 8 = 0 ∧ w ≤ 128 ∧ a + w / 8 ≤ n ∧ 0 < w / 8) :
    memLoad (memStore k (p + BitVec.ofNat 64 a) v) (p + BitVec.ofNat 64 a) w = v :=
  (f.ofSpace hs).load_store_self a h.1 h.2.1 h.2.2.1 h.2.2.2 v

/-- A load inside a region past a store outside it. -/
theorem skipOut (f : Region k₀ p n) {a r : Nat} {x : BitVec 64} {w : Nat} (v : BitVec w)
    (hs : Memory.space k = Memory.space k₀) (ha : a + r / 8 ≤ n) (hr : 0 < r / 8)
    (hap : Apart k₀ (p + BitVec.ofNat 64 a) (r / 8) x (w / 8)) :
    memLoad (memStore k x v) (p + BitVec.ofNat 64 a) r = memLoad k (p + BitVec.ofNat 64 a) r :=
  memLoad_memStore_apart_kernel k v ((f.ofSpace hs).readAt a (r / 8) ha hr).1 (Apart.of_space' hs hap)

/-- A sub-range of one region apart from a sub-range of a region apart from it. -/
theorem apartBoth {q : BitVec 64} {m : Nat} (f : Region k₀ p n) (g : Region k₀ q m)
    (sep : Apart k₀ p n q m) (a la b lb : Nat) (ha : a + la ≤ n) (hb : b + lb ≤ m) (hla : 0 < la) (hlb : 0 < lb) :
    Apart k₀ (p + BitVec.ofNat 64 a) la (q + BitVec.ofNat 64 b) lb :=
  (g.apartOut (f.apartOut sep.symm a la ha hla).symm b lb hb hlb)

end ProvableZdr.Llama2c.Musl.Fmt.Region
