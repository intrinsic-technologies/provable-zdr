import P256.Proofs.Program.Code

namespace ProvableZdr.Gate.Proof.CallSetup
open Prelude X86 P256.Spec.Program.Routines

theorem p256_outside {a : BitVec 64} (high : 0x300000 ≤ a.toNat) : ¬ InProgram a := by
  intro ⟨b, fetch⟩
  let text : ImageSection := ⟨P256.Spec.Program.Extracted.textAddress, P256.Spec.Program.Extracted.textBytes⟩
  let ro : ImageSection := ⟨P256.Spec.Program.Extracted.rodataAddress, P256.Spec.Program.Extracted.rodataBytes⟩
  have miss {sec : ImageSection} (last : sec.address.toNat + sec.bytes.size ≤ 0x300000) :
      sec.fetchByte a = none := by
    have gap : ¬ (a - sec.address).toNat < sec.bytes.size := by
      rw [BitVec.toNat_sub_of_le (show sec.address ≤ a by rw [BitVec.le_def]; omega)]
      omega
    simp only [ImageSection.fetchByte, Bytes.Chunked.get?, gap, ↓reduceIte]
  change (text.fetchByte a).or ((ro.fetchByte a).or none) = some b at fetch
  rw [miss (sec := text) (by decide +kernel), miss (sec := ro) (by decide +kernel)] at fetch
  contradiction

/-- Endpoints suffice even when writes occur in a different order from their addresses. -/
private def apart (a b : MemoryRegion) : Bool :=
  a.size == 0 || b.size == 0 || a.start + a.size ≤ b.start || b.start + b.size ≤ a.start

private theorem disjoint {a b : MemoryRegion} (h : apart a b) : a.Disjoint b := by
  intro x ha hb
  simp only [apart, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨la, ua⟩ := ha
  obtain ⟨lb, ub⟩ := hb
  omega

private theorem separate {n : Nat} (written : Vector MemoryRegion n) (reads : List MemoryRegion)
    (pairs : ∀ i j : Fin n, i < j → apart written[i] written[j])
    (high : ∀ w ∈ written.toList, 0x300000 ≤ w.start)
    (cross : ∀ w ∈ written.toList, ∀ r ∈ reads, apart r w) : MemorySeparation written reads := by
  refine ⟨fun i j ij => disjoint (pairs i j ij), ?_⟩
  intro w wm
  have mem : w ∈ written.toList := by simpa using wm
  refine ⟨fun r rm => disjoint (cross w mem r rm), ?_⟩
  intro a hit bad
  have lo := Nat.le_trans (high w mem) hit.1
  rcases bad with image | pt
  · exact p256_outside lo image
  · change 0x1000 ≤ a.toNat ∧ a.toNat < 0x3000 at pt
    omega

/-- The gate's first P-256 CALL has two descriptor words, one 32-byte input,
two writable statics, an empty arena, and 560 bytes below the saved return PC. -/
theorem secret_separation :
    let heap : MemoryRegion := ⟨0x301000, 0⟩
    let stack : MemoryRegion := ⟨0x447798, 576⟩
    let out : MemoryRegion := ⟨0x447bb0, 40⟩
    let reads : List MemoryRegion := [⟨0x447b10,8⟩, ⟨0x447ac8,8⟩, ⟨0x4479f0,32⟩]
    MemorySeparation #v[heap, allocatorStateRegion, randomSourceRegion, stack] reads ∧
    MemorySeparation #v[out, heap, allocatorStateRegion, randomSourceRegion, stack] reads := by
  constructor <;> apply separate
  all_goals decide +kernel

end ProvableZdr.Gate.Proof.CallSetup
