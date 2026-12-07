/- Provenance: vendored with the crypto proofs (see gateway/crypto/). The crypto proofs took it
from the `X86Proofs/` library of lean-x86-proofs (November 2026); it was then ported to the
pinned lean-x86. It differs from the pinned lean-x86-proofs, so it is
kept here, under namespace `AesGcm.CFG` (renamed from the source's `X86Proofs`). Neither source
repository had a licence file. -/
import Prelude.Memory
import AesGcm.Proofs.CFG.Refine.Store
import X86Proofs.Program.ReadWrite.Bytes
import X86Proofs.Program.ReadWrite.Store
import X86Proofs.Step.Paging

open _root_.X86Proofs

namespace AesGcm.CFG

open X86 X86.Machine X86.UserProcess Prelude

variable {mem : Ram}

theorem ofNat_toNat_add (a : BitVec 64) (i : Nat) :
    BitVec.ofNat 64 (a.toNat + i) = a + BitVec.ofNat 64 i := by
  rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem Bytes.of_hasBytes {region : MemoryRegion} {bytes : ByteArray}
    (h : region.HasBytes mem bytes) :
    Bytes mem (BitVec.ofNat 64 region.start) bytes.size
      (fun i => if hi : i < bytes.size then bytes[i] else 0) := by
  intro i hi
  rw [← BitVec.ofNat_add, h.2 ⟨i, hi⟩]
  simp only [hi, ↓reduceDIte]

end AesGcm.CFG

namespace AesGcm.CFG.Refine

open X86 X86.Machine X86.UserProcess AesGcm.CFG Prelude _root_.X86Proofs

variable {mem : Ram}

theorem contains_iff {r : MemoryRegion} {x : Nat} :
    r.Contains x ↔ r.start ≤ x ∧ x < r.start + r.size := by
  unfold MemoryRegion.Contains
  exact Iff.rfl

private theorem contains_add_ofNat' {region : MemoryRegion} {a : BitVec 64} {len i : Nat}
    (hstart : region.start ≤ a.toNat) (hend : a.toNat + len ≤ region.start + region.size)
    (hlow : a.toNat + len ≤ 2 ^ 64) (hi : i < len) :
    region.Contains (a + BitVec.ofNat 64 i).toNat := by
  have ha : (a + BitVec.ofNat 64 i).toNat = a.toNat + i := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (a := i) (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [MemoryRegion.Contains, ha]
  omega

theorem Readable.of_allocated {region : MemoryRegion} {a : BitVec 64} {len : Nat}
    (hbound : region.Bounded) (halloc : region.Allocated mem)
    (hstart : region.start ≤ a.toNat) (hend : a.toNat + len ≤ region.start + region.size) :
    Readable mem a len := by
  have hlow : a.toNat + len ≤ 2 ^ 32 := by
    have : region.start + region.size < 2 ^ 32 := hbound
    omega
  refine ⟨hlow, fun i hi => ?_⟩
  obtain ⟨byte, hbyte⟩ := halloc _ (contains_add_ofNat' hstart hend (by omega) hi)
  rw [hbyte]
  rfl

theorem not_pageTableEntriesApart_frames {n : Nat} (h : ¬ PageTableEntriesApart n 1) :
    0x1000 ≤ n ∧ n < 0x3000 := by
  simp only [PageTableEntriesApart] at h
  omega

theorem Writable.of_avoids {code : CodeMap} {region : MemoryRegion}
    {forbidden : BitVec 64 → Prop} {a : BitVec 64} {len : Nat}
    (hbound : region.Bounded) (halloc : region.Allocated mem)
    (havoid : region.Avoids forbidden) (hcode : ∀ x ∈ code, forbidden x.1)
    (htables : ∀ b : BitVec 64, ¬ PageTableEntriesApart b.toNat 1 → forbidden b)
    (hstart : region.start ≤ a.toNat) (hend : a.toNat + len ≤ region.start + region.size)
    (hpos : 0 < len) : Writable code mem a len := by
  have hr := Readable.of_allocated hbound halloc hstart hend
  have hc : ∀ i < len, region.Contains (a + BitVec.ofNat 64 i).toNat := fun i hi =>
    contains_add_ofNat' hstart hend (by have := hr.low; omega) hi
  refine ⟨hr, PageTableEntriesApart.of_bytes hpos hr.low fun i hi => ?_, fun x hx i hi he => ?_⟩
  · exact Decidable.byContradiction fun hn => havoid _ (hc i hi) (htables _ hn)
  · exact havoid _ (hc i hi) (he ▸ hcode x hx)

private theorem loadBytes_loop_isSome {a : BitVec 64} {count current shift accumulator : Nat}
    {value : BitVec 64} (h : loadBytes.loop mem a count current shift accumulator = .ok value)
    {i : Nat} (hi : i < count) : (mem[a + BitVec.ofNat 64 (current + i)]?).isSome := by
  induction count generalizing current shift accumulator i with
  | zero => omega
  | succ count ih =>
    cases hread : mem[addAddress a current]? with
    | none =>
      simp only [loadBytes.loop, hread] at h
      cases h
    | some byte =>
      have htail : loadBytes.loop mem a count (current + 1) (shift + 8)
          (accumulator + byte.toNat * 2 ^ shift) = .ok value := by
        simpa only [loadBytes.loop, hread] using h
      cases i with
      | zero =>
        change (mem[addAddress a current]?).isSome
        rw [hread]
        rfl
      | succ i =>
        simpa only [Nat.add_assoc, Nat.add_comm 1 i] using ih htail (by omega : i < count)

theorem bytes_of_word64At {region : MemoryRegion} {value : BitVec 64}
    (h : region.Word64At mem value) :
    Bytes mem (BitVec.ofNat 64 region.start) 8 (storedByte value) := by
  have hp : ∀ i < 64 / 8, (mem[BitVec.ofNat 64 region.start + BitVec.ofNat 64 i]?).isSome :=
    fun i hi => by simpa only [Nat.zero_add] using loadBytes_loop_isSome h.2 hi
  have hb := Bytes.of_memLoad (n := 64) hp
  have hload : memLoad mem (BitVec.ofNat 64 region.start) 64 = value :=
    Except.ok.inj ((Bytes.loadBytes64 hb).symm.trans h.2)
  rwa [hload] at hb

theorem memLoad_of_word64At {region : MemoryRegion} {value : BitVec 64}
    (h : region.Word64At mem value) :
    memLoad mem (BitVec.ofNat 64 region.start) 64 = value :=
  (bytes_of_word64At h).memLoad (n := 64) (by decide) (by decide)

theorem readable_of_word64At {region : MemoryRegion} {value : BitVec 64}
    (h : region.Word64At mem value) (hbound : region.Bounded) :
    Readable mem (BitVec.ofNat 64 region.start) 8 := by
  have hlow : region.start + 8 < 2 ^ 32 := by
    have h8 : region.size = 8 := h.1.symm
    have : region.start + region.size < 2 ^ 32 := hbound
    omega
  refine ⟨?_, fun i hi => ?_⟩
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [bytes_of_word64At h i hi]
    rfl

theorem Readable.of_hasBytes {region : MemoryRegion} {bytes : ByteArray}
    (h : region.HasBytes mem bytes) (hbound : region.Bounded) :
    Readable mem (BitVec.ofNat 64 region.start) bytes.size := by
  have hlow : region.start + bytes.size < 2 ^ 32 := by
    have hs : bytes.size = region.size := h.1
    have : region.start + region.size < 2 ^ 32 := hbound
    omega
  refine ⟨?_, fun i hi => ?_⟩
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Bytes.of_hasBytes h i hi]
    rfl

theorem apart_of_avoids {region : MemoryRegion} {forbidden : BitVec 64 → Prop} {lo hi : Nat}
    (havoid : region.Avoids forbidden)
    (hforbidden : ∀ a : BitVec 64, lo ≤ a.toNat → a.toNat < hi → forbidden a)
    (hpos : 0 < region.size) (hlo : lo < hi) (hhi : hi ≤ 2 ^ 64) :
    region.start + region.size ≤ lo ∨ hi ≤ region.start := by
  refine Decidable.byContradiction fun hn => ?_
  have hmax : (BitVec.ofNat 64 (max region.start lo)).toNat = max region.start lo := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact havoid (BitVec.ofNat 64 (max region.start lo))
    (by rw [MemoryRegion.Contains, hmax]; omega)
    (hforbidden _ (by rw [hmax]; omega) (by rw [hmax]; omega))

end AesGcm.CFG.Refine
