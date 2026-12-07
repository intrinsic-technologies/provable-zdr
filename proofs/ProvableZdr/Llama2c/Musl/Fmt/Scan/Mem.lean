import ProvableZdr.Llama2c.Musl.Fmt.Region

/-! # Memory reasoning in the normal form `base + literal`

The sscanf proofs keep every stack and FILE address as `B + a`, where `B` is the
base of a `Region` and `a` is a numeral. The lemmas below let `simp` decide
guards (`Readable`, `Writable`) and loads after stores, discharging the numeric
side conditions with `decide` and the address-space ones with `space_memStore`
(`scan_disch`). -/

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c ProvableZdr.Llama2c.Img

namespace ProvableZdr.Llama2c.Musl.Fmt.Scan

/-! ## Address normal form -/

theorem add_sub_lit (B a b : BitVec 64) : B + a - b = B + (a - b) := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]

theorem add_add_lit (B a b : BitVec 64) : B + a + b = B + (a + b) := BitVec.add_assoc _ _ _

theorem ofNat_toNat64 (a : BitVec 64) : BitVec.ofNat 64 a.toNat = a := by simp

/-- Discharger for the side conditions of the region lemmas. -/
macro "scan_disch" : tactic =>
  `(tactic| first
    | decide
    | (simp only [space_memStore]; done)
    | (simp only [space_memStore]; assumption)
    | assumption)

/-! ## Guards and loads in one region -/

end Scan
namespace Region
open Scan
variable {m₀ k : KernelData} {B : BitVec 64} {n : Nat}

theorem rdL (f : Region m₀ B n) {a : BitVec 64} {len : Nat} (hs : Memory.space k = Memory.space m₀)
    (h : a.toNat + len ≤ n ∧ 0 < len) : Readable k (B + a) len := by
  have := (f.ofSpace hs).readAt a.toNat len h.1 h.2
  rwa [ofNat_toNat64] at this

theorem wrL (f : Region m₀ B n) {a : BitVec 64} {len : Nat} (hs : Memory.space k = Memory.space m₀)
    (h : a.toNat + len ≤ n ∧ 0 < len) : Writable code k (B + a) len := by
  have := (f.ofSpace hs).writeAt a.toNat len h.1 h.2
  rwa [ofNat_toNat64] at this

theorem rd0L (f : Region m₀ B n) {len : Nat} (hs : Memory.space k = Memory.space m₀)
    (h : len ≤ n ∧ 0 < len) : Readable k B len := by
  simpa using f.rdL (a := 0) hs (by simpa using h)

theorem wr0L (f : Region m₀ B n) {len : Nat} (hs : Memory.space k = Memory.space m₀)
    (h : len ≤ n ∧ 0 < len) : Writable code k B len := by
  simpa using f.wrL (a := 0) hs (by simpa using h)

theorem hitL (f : Region m₀ B n) {a : BitVec 64} {w : Nat} (v : BitVec w)
    (hs : Memory.space k = Memory.space m₀)
    (h : w % 8 = 0 ∧ w ≤ 128 ∧ a.toNat + w / 8 ≤ n ∧ 0 < w / 8) :
    memLoad (memStore k (B + a) v) (B + a) w = v :=
  memLoad_memStore_kernel code k _ h.1 h.2.1 v (f.wrL hs ⟨h.2.2.1, h.2.2.2⟩)

theorem hit0L (f : Region m₀ B n) {w : Nat} (v : BitVec w)
    (hs : Memory.space k = Memory.space m₀)
    (h : w % 8 = 0 ∧ w ≤ 128 ∧ w / 8 ≤ n ∧ 0 < w / 8) :
    memLoad (memStore k B v) B w = v :=
  memLoad_memStore_kernel code k _ h.1 h.2.1 v (f.wr0L hs ⟨h.2.2.1, h.2.2.2⟩)

theorem skipL (f : Region m₀ B n) {a b : BitVec 64} {w r : Nat} (v : BitVec w)
    (hs : Memory.space k = Memory.space m₀)
    (h : a.toNat + r / 8 ≤ n ∧ b.toNat + w / 8 ≤ n ∧ 0 < r / 8 ∧ 0 < w / 8 ∧
      (a.toNat + r / 8 ≤ b.toNat ∨ b.toNat + w / 8 ≤ a.toNat)) :
    memLoad (memStore k (B + b) v) (B + a) r = memLoad k (B + a) r := by
  have := Region.skip f (k := k) (a := a.toNat) (b := b.toNat) v hs h
  rwa [ofNat_toNat64, ofNat_toNat64] at this

theorem skipA0L (f : Region m₀ B n) {b : BitVec 64} {w r : Nat} (v : BitVec w)
    (hs : Memory.space k = Memory.space m₀)
    (h : r / 8 ≤ n ∧ b.toNat + w / 8 ≤ n ∧ 0 < r / 8 ∧ 0 < w / 8 ∧ r / 8 ≤ b.toNat) :
    memLoad (memStore k (B + b) v) B r = memLoad k B r := by
  have z : (0 : BitVec 64).toNat = 0 := rfl
  have := f.skipL (a := 0) (b := b) (r := r) v hs (by rw [z]; omega)
  simpa using this

theorem skipB0L (f : Region m₀ B n) {a : BitVec 64} {w r : Nat} (v : BitVec w)
    (hs : Memory.space k = Memory.space m₀)
    (h : a.toNat + r / 8 ≤ n ∧ w / 8 ≤ n ∧ 0 < r / 8 ∧ 0 < w / 8 ∧ w / 8 ≤ a.toNat) :
    memLoad (memStore k B v) (B + a) r = memLoad k (B + a) r := by
  have z : (0 : BitVec 64).toNat = 0 := rfl
  have := f.skipL (a := a) (b := 0) (r := r) v hs (by rw [z]; omega)
  simpa using this

end Region
namespace Scan

/-! ## Two regions apart -/

/-- Two regions whose bytes are apart. -/
structure Sep (m₀ : KernelData) (p : BitVec 64) (n : Nat) (q : BitVec 64) (l : Nat) : Prop where
  left : Region m₀ p n
  right : Region m₀ q l
  apart : Apart m₀ p n q l

namespace Sep
variable {m₀ k : KernelData} {p q : BitVec 64} {n l : Nat}

theorem symm (s : Sep m₀ p n q l) : Sep m₀ q l p n := ⟨s.right, s.left, s.apart.symm⟩

/-- A load in the left region past a store in the right one. -/
theorem out (s : Sep m₀ p n q l) {a b : BitVec 64} {w r : Nat} (v : BitVec w)
    (hs : Memory.space k = Memory.space m₀)
    (h : a.toNat + r / 8 ≤ n ∧ b.toNat + w / 8 ≤ l ∧ 0 < r / 8 ∧ 0 < w / 8) :
    memLoad (memStore k (q + b) v) (p + a) r = memLoad k (p + a) r := by
  have sep := s.left.apartBoth s.right s.apart a.toNat (r / 8) b.toNat (w / 8) h.1 h.2.1 h.2.2.1 h.2.2.2
  rw [ofNat_toNat64, ofNat_toNat64] at sep
  exact memLoad_memStore_apart_kernel k v (s.left.rdL hs ⟨h.1, h.2.2.1⟩).1 (Apart.of_space' hs sep)

theorem outA0 (s : Sep m₀ p n q l) {b : BitVec 64} {w r : Nat} (v : BitVec w)
    (hs : Memory.space k = Memory.space m₀)
    (h : r / 8 ≤ n ∧ b.toNat + w / 8 ≤ l ∧ 0 < r / 8 ∧ 0 < w / 8) :
    memLoad (memStore k (q + b) v) p r = memLoad k p r := by
  simpa using s.out (a := 0) (b := b) v hs (by simpa using h)

theorem outB0 (s : Sep m₀ p n q l) {a : BitVec 64} {w r : Nat} (v : BitVec w)
    (hs : Memory.space k = Memory.space m₀)
    (h : a.toNat + r / 8 ≤ n ∧ w / 8 ≤ l ∧ 0 < r / 8 ∧ 0 < w / 8) :
    memLoad (memStore k q v) (p + a) r = memLoad k (p + a) r := by
  simpa using s.out (a := a) (b := 0) v hs (by simpa using h)

theorem ofSpace (s : Sep m₀ p n q l) (hs : Memory.space k = Memory.space m₀) : Sep k p n q l :=
  ⟨s.left.ofSpace hs, s.right.ofSpace hs, Apart.of_space' hs s.apart⟩

/-- A sub-range of the right region. -/
theorem subR (s : Sep m₀ p n q l) (off len : Nat) (h : off + len ≤ l) (nz : 0 < len) :
    Sep m₀ p n (q + BitVec.ofNat 64 off) len :=
  ⟨s.left, s.right.sub off len h nz, s.right.apartOut s.apart off len h nz⟩

theorem subR0 (s : Sep m₀ p n q l) (len : Nat) (h : len ≤ l) (nz : 0 < len) : Sep m₀ p n q len := by
  simpa using s.subR 0 len (by omega) nz

theorem outAB0 (s : Sep m₀ p n q l) {w r : Nat} (v : BitVec w)
    (hs : Memory.space k = Memory.space m₀)
    (h : r / 8 ≤ n ∧ w / 8 ≤ l ∧ 0 < r / 8 ∧ 0 < w / 8) :
    memLoad (memStore k q v) p r = memLoad k p r := by
  simpa using s.out (a := 0) (b := 0) (w := w) (r := r) v hs (by simpa using h)

end Sep

/-- A load from read-only bytes apart from a region, past a store in that region. -/
theorem _root_.ProvableZdr.Llama2c.Musl.Fmt.Region.outRead {m₀ k : KernelData} {B x : BitVec 64} {n len : Nat} (f : Region m₀ B n)
    (sep : Apart m₀ x len B n) (low : x.toNat + len ≤ Memory.userLimit) {b : BitVec 64} {w r : Nat}
    (v : BitVec w) (hs : Memory.space k = Memory.space m₀)
    (h : r / 8 ≤ len ∧ b.toNat + w / 8 ≤ n ∧ 0 < w / 8) :
    memLoad (memStore k (B + b) v) x r = memLoad k x r := by
  have sub := f.apartOut sep b.toNat (w / 8) h.2.1 h.2.2
  rw [ofNat_toNat64] at sub
  have sub' : Apart m₀ x (r / 8) (B + b) (w / 8) := fun i hi j hj => sub i (by omega) j hj
  exact memLoad_memStore_apart_kernel k v (by omega) (Apart.of_space' hs sub')

/-- `outRead` for a store at the region's base. -/
theorem _root_.ProvableZdr.Llama2c.Musl.Fmt.Region.outRead0 {m₀ k : KernelData} {B x : BitVec 64} {n len : Nat}
    (f : Region m₀ B n) (sep : Apart m₀ x len B n) (low : x.toNat + len ≤ Memory.userLimit) {w r : Nat}
    (v : BitVec w) (hs : Memory.space k = Memory.space m₀) (h : r / 8 ≤ len ∧ w / 8 ≤ n ∧ 0 < w / 8) :
    memLoad (memStore k B v) x r = memLoad k x r := by
  have := f.outRead sep low (b := 0) v hs (by simpa using h)
  simpa using this

end ProvableZdr.Llama2c.Musl.Fmt.Scan
