/- Provenance: vendored with the crypto proofs (see gateway/crypto/). The crypto proofs took it
from the `X86Proofs/` library of lean-x86-proofs (November 2026); it was then ported to the
pinned lean-x86. It differs from the pinned lean-x86-proofs, so it is
kept here, under namespace `AesGcm.CFG` (renamed from the source's `X86Proofs`). Neither source
repository had a licence file. -/
import AesGcm.Proofs.CFG.Lift.IR
import AesGcm.Proofs.CFG.Refine.StoreAttr

open _root_.X86Proofs

namespace AesGcm.CFG.Refine

open X86 X86.Machine X86.UserProcess AesGcm.CFG AesGcm.CFG.Lift Prelude _root_.X86Proofs

def InRegion (r : MemoryRegion) (a : BitVec 64) (n : Nat) : Prop :=
  r.start ≤ a.toNat ∧ a.toNat + n ≤ r.start + r.size ∧ a.toNat + n ≤ 2 ^ 64

def InRegions (regions : List MemoryRegion) (a : BitVec 64) (n : Nat) : Prop :=
  ∃ r ∈ regions, InRegion r a n

def Outside (regions : List MemoryRegion) (a : BitVec 64) (n : Nat) : Prop :=
  a.toNat + n ≤ 2 ^ 64 ∧ ∀ r ∈ regions, a.toNat + n ≤ r.start ∨ r.start + r.size ≤ a.toNat

def RegionsWithin (small big : List MemoryRegion) : Prop :=
  ∀ r ∈ small, ∃ r' ∈ big, r'.start ≤ r.start ∧ r.start + r.size ≤ r'.start + r'.size

structure RamWriteFrame (original mem : Ram) (regions : List MemoryRegion) : Prop where
  outside : ∀ x : BitVec 64, Outside regions x 1 → mem[x]? = original[x]?
  present : ∀ x : BitVec 64, (original[x]?).isSome → (mem[x]?).isSome

structure Readable (mem : Ram) (a : BitVec 64) (len : Nat) : Prop where
  low : a.toNat + len ≤ 2 ^ 32
  present : ∀ i < len, (mem[a + BitVec.ofNat 64 i]?).isSome

structure Writable (code : CodeMap) (mem : Ram) (a : BitVec 64) (len : Nat) : Prop where
  readable : Readable mem a len
  tables : PageTableEntriesApart a.toNat len
  notCode : ∀ x ∈ code, ∀ i < len, x.1 ≠ a + BitVec.ofNat 64 i

def wordAddr (base : BitVec 64) (width i : Nat) : BitVec 64 :=
  base + BitVec.ofNat 64 (width / 8 * i)

def WordsAt (mem : Ram) (base : BitVec 64) (width : Nat) {n : Nat}
    (vals : Vector (BitVec width) n) : Prop :=
  ∀ i (h : i < n), memLoad mem (wordAddr base width i) width = vals[i]

end AesGcm.CFG.Refine
