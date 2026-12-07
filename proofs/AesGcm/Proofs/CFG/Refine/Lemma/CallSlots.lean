/- Provenance: vendored with the crypto proofs (see gateway/crypto/). The crypto proofs took it
from the `X86Proofs/` library of lean-x86-proofs (November 2026); it was then ported to the
pinned lean-x86. It differs from the pinned lean-x86-proofs, so it is
kept here, under namespace `AesGcm.CFG` (renamed from the source's `X86Proofs`). Neither source
repository had a licence file. -/
import AesGcm.Proofs.CFG.Lift.Sections
import AesGcm.Proofs.CFG.Refine.Frame
import X86Proofs.Program.ReadWrite.Bytes

open _root_.X86Proofs

namespace AesGcm.CFG.Refine

open X86 X86.Machine X86.UserProcess AesGcm.CFG AesGcm.CFG.Lift Prelude _root_.X86Proofs

theorem exists_mem_toCodeMap {sections : ImageSections} {s : ImageSection} (hs : s ∈ sections)
    {a : BitVec 64} (h₁ : s.address.toNat ≤ a.toNat)
    (h₂ : a.toNat < s.address.toNat + s.bytes.size) : ∃ b, (a, b) ∈ sections.toCodeMap := by
  have hi : a.toNat - s.address.toNat < s.bytes.toList.length := by
    rw [chunked_toList_length]
    omega
  have ha : s.address + BitVec.ofNat 64 (a.toNat - s.address.toNat) = a := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    have := a.isLt
    rw [Nat.mod_eq_of_lt (a := a.toNat - s.address.toNat) (by omega)]
    rw [show s.address.toNat + (a.toNat - s.address.toNat) = a.toNat by omega,
      Nat.mod_eq_of_lt this]
  have h := mem_codeRange s.address s.bytes.toList _ hi
  rw [ha] at h
  exact ⟨_, List.mem_flatMap.2 ⟨s, hs, h⟩⟩

namespace FrameInfo

def callSlotBytes (m : FrameInfo) : CodeMap :=
  m.callSlots.flatMap fun c => codeRange c.1 (wordBytes c.2)

theorem mem_callSlotBytes {m : FrameInfo} {c : BitVec 64 × BitVec 64} (hc : c ∈ m.callSlots)
    {i : Nat} (hi : i < 8) : (c.1 + BitVec.ofNat 64 i, storedByte c.2 i) ∈ m.callSlotBytes := by
  refine List.mem_flatMap.2 ⟨c, hc, ?_⟩
  have := mem_codeRange c.1 (wordBytes c.2) i (by simp only [wordBytes, List.length_ofFn]; omega)
  simpa only [wordBytes, List.getElem_ofFn] using this

theorem callSlots_of_loaded {m : FrameInfo} {mem : Ram}
    (hloaded : ∀ x ∈ m.callSlotBytes, mem[x.1]? = some x.2)
    (hlow : ∀ c ∈ m.callSlots, c.1.toNat + 8 ≤ 2 ^ 32) :
    ∀ c ∈ m.callSlots, Readable mem c.1 8 ∧ memLoad mem c.1 64 = c.2 := by
  intro c hc
  have hb : Bytes mem c.1 (64 / 8) (storedByte c.2) := fun i hi =>
    hloaded _ (mem_callSlotBytes hc (by omega))
  exact ⟨⟨hlow c hc, fun i hi => by rw [hb i (by omega)]; rfl⟩,
    hb.memLoad (by decide) (by decide)⟩

def CallSlotsIn (m : FrameInfo) (s : ImageSection) : Prop :=
  ∀ c ∈ m.callSlots, c.1.toNat + 8 ≤ 2 ^ 32 ∧ s.address.toNat ≤ c.1.toNat ∧
    8 ≤ s.bytes.chunkSize ∧ c.1.toNat - s.address.toNat + 8 ≤ s.bytes.size ∧
    chunkedRead s.bytes (c.1.toNat - s.address.toNat) 8 = wordBytes c.2

instance (m : FrameInfo) (s : ImageSection) : Decidable (m.CallSlotsIn s) := by
  unfold CallSlotsIn
  infer_instance

theorem callSlotBytes_sub {m : FrameInfo} {sections : ImageSections} {s : ImageSection}
    (hs : s ∈ sections) (h : m.CallSlotsIn s) : ∀ x ∈ m.callSlotBytes, x ∈ sections.toCodeMap := by
  intro x hx
  obtain ⟨c, hc, hx⟩ := List.mem_flatMap.1 hx
  obtain ⟨-, hge, hcs, hle, hread⟩ := h c hc
  have hp : s.address + BitVec.ofNat 64 (c.1.toNat - s.address.toNat) = c.1 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    have := c.1.isLt
    rw [Nat.mod_eq_of_lt (a := c.1.toNat - s.address.toNat) (by omega),
      show s.address.toNat + (c.1.toNat - s.address.toNat) = c.1.toNat by omega,
      Nat.mod_eq_of_lt this]
  exact codeRange_sub_section hs _ 8 hread hcs hle hp x hx

theorem callSlots_of_section {m : FrameInfo} {sections : ImageSections} {s : ImageSection}
    (hs : s ∈ sections) (h : m.CallSlotsIn s) {mem : Ram}
    (hloaded : ∀ x ∈ sections.toCodeMap, mem[x.1]? = some x.2) :
    ∀ c ∈ m.callSlots, Readable mem c.1 8 ∧ memLoad mem c.1 64 = c.2 :=
  callSlots_of_loaded (fun x hx => hloaded x (callSlotBytes_sub hs h x hx)) fun c hc => (h c hc).1

def CallSlotSpanIn (m : FrameInfo) (s : ImageSection) : Prop :=
  s.address.toNat ≤ slotsLow m.callSlots ∧
    slotsHigh m.callSlots ≤ s.address.toNat + s.bytes.size

instance (m : FrameInfo) (s : ImageSection) : Decidable (m.CallSlotSpanIn s) := by
  unfold CallSlotSpanIn
  infer_instance

theorem callSlotSpan_of_section {m : FrameInfo} {sections : ImageSections} {s : ImageSection}
    (hs : s ∈ sections) (h : m.CallSlotSpanIn s) :
    ∀ a : BitVec 64, slotsLow m.callSlots ≤ a.toNat → a.toNat < slotsHigh m.callSlots →
      ∃ b, (a, b) ∈ sections.toCodeMap :=
  fun _ h₁ h₂ => exists_mem_toCodeMap hs (by have := h.1; omega) (by have := h.2; omega)

theorem slotsLow_lt_slotsHigh {cs : List (BitVec 64 × BitVec 64)} (h : cs ≠ []) :
    slotsLow cs < slotsHigh cs := by
  cases cs with
  | nil => exact absurd rfl h
  | cons c rest =>
    simp only [slotsLow, slotsHigh, List.map_cons, List.foldr_cons]
    omega

theorem slotsHigh_le {cs : List (BitVec 64 × BitVec 64)} {b : Nat}
    (h : ∀ c ∈ cs, c.1.toNat + 8 ≤ b) : slotsHigh cs ≤ b := by
  induction cs with
  | nil => exact Nat.zero_le _
  | cons c rest ih =>
    simp only [slotsHigh, List.map_cons, List.foldr_cons] at ih ⊢
    have := h c List.mem_cons_self
    have := ih fun c' hc' => h c' (List.mem_cons_of_mem _ hc')
    omega

end FrameInfo

end AesGcm.CFG.Refine
