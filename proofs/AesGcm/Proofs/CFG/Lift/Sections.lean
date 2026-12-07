/- Provenance: vendored with the crypto proofs (see gateway/crypto/). The crypto proofs took it
from the `X86Proofs/` library of lean-x86-proofs (November 2026); it was then ported to the
pinned lean-x86. It differs from the pinned lean-x86-proofs, so it is
kept here, under namespace `AesGcm.CFG` (renamed from the source's `X86Proofs`). Neither source
repository had a licence file. -/
import X86Proofs.Program.Entry

open _root_.X86Proofs

namespace AesGcm.CFG.Lift

open X86 X86.UserProcess _root_.AesGcm.CFG _root_.X86Proofs

theorem codeRange_sub_section {sections : Prelude.ImageSections} {s : Prelude.ImageSection}
    (hs : s ∈ sections) (off len : Nat) {bytes : List UInt8} {p : BitVec 64}
    (h : chunkedRead s.bytes off len = bytes) (hc : len ≤ s.bytes.chunkSize)
    (hle : off + len ≤ s.bytes.size) (hp : s.address + BitVec.ofNat 64 off = p) :
    ∀ x ∈ codeRange p bytes, x ∈ sections.toCodeMap := by
  subst h hp
  rw [← chunked_toListFrom_eq_read _ hc hle, ← chunked_toList_slice _ _ _ hle]
  exact fun x hx => List.mem_flatMap.2 ⟨s, hs, codeRange_slice_subset _ _ off len x hx⟩

theorem codeRange_sub_section_append {sections : Prelude.ImageSections} {s : Prelude.ImageSection}
    (hs : s ∈ sections) (off len : Nat) {bytes rest : List UInt8} {p q : BitVec 64}
    (h : chunkedRead s.bytes off len = bytes) (hc : len ≤ s.bytes.chunkSize)
    (hle : off + len ≤ s.bytes.size) (hp : s.address + BitVec.ofNat 64 off = p)
    (hq : p + BitVec.ofNat 64 len = q) (hrest : ∀ x ∈ codeRange q rest, x ∈ sections.toCodeMap) :
    ∀ x ∈ codeRange p (bytes ++ rest), x ∈ sections.toCodeMap := by
  have hlen : bytes.length = len := by
    rw [← h, ← chunked_toListFrom_eq_read _ hc hle, chunked_toListFrom_length]
  intro x hx
  rw [codeRange_append, hlen, hq] at hx
  exact (List.mem_append.1 hx).elim (codeRange_sub_section hs off len h hc hle hp x) (hrest x)

def sectionCode (s : Prelude.ImageSection) (pieces : List (Nat × Nat)) : CodeMap :=
  pieces.flatMap fun q => codeRange (s.address + BitVec.ofNat 64 q.1) (chunkedRead s.bytes q.1 q.2)

theorem sectionCode_sub {sections : Prelude.ImageSections} {s : Prelude.ImageSection}
    (hs : s ∈ sections) {pieces : List (Nat × Nat)}
    (h : ∀ q ∈ pieces, q.2 ≤ s.bytes.chunkSize ∧ q.1 + q.2 ≤ s.bytes.size) :
    ∀ x ∈ sectionCode s pieces, x ∈ sections.toCodeMap := by
  intro x hx
  obtain ⟨q, hq, hx⟩ := List.mem_flatMap.1 hx
  exact codeRange_sub_section hs q.1 q.2 rfl (h q hq).1 (h q hq).2 rfl x hx

end AesGcm.CFG.Lift
