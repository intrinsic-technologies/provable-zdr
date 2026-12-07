import ProvableZdr.Gate.CryptoBridge.AesGcm.Fetch
import ProvableZdr.Gate.CryptoBridge.AesGcm.Guards
import X86Proofs.Lift.Lemma.Effect

namespace ProvableZdr.Gate.CryptoBridge.AesGcm
open X86 X86.Machine X86.UserProcess X86Proofs LinuxUser Prelude Proof Spec Spec.Gate
open _root_.AesGcm.Spec.Program

/-- Address bounds for the two immutable extracted sections. -/
theorem program_range {a : BitVec 64} (h : InProgram a) : 0x30000000 ≤ a.toNat ∧ a.toNat < 0x32000000 := by
  obtain ⟨b, member⟩ := h
  simp only [Extracted.programImage, Extracted.programSections, ImageSections.toCodeMap,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, ImageSection.toCodeMap,
    List.mem_append] at member
  rcases member with h | h
  · obtain ⟨i, eq⟩ := (mem_codeRange_iff _ _ _).mp h
    have size : Extracted.textBytes.toList.length = 0xaaaf := chunked_toList_length _
    have off := Nat.lt_of_lt_of_le i.isLt (Nat.le_of_eq size)
    have addr := congrArg Prod.fst eq
    change a = 0x30000000#64 + BitVec.ofNat 64 i.val at addr
    rw [addr, BitVec.toNat_add]
    change 0x30000000 ≤ (0x30000000 + i.val % 2^64) % 2^64 ∧ (0x30000000 + i.val % 2^64) % 2^64 < 0x32000000
    omega
  · obtain ⟨i, eq⟩ := (mem_codeRange_iff _ _ _).mp h
    have size : Extracted.rodataBytes.toList.length = 0x1250 := chunked_toList_length _
    have off := Nat.lt_of_lt_of_le i.isLt (Nat.le_of_eq size)
    have addr := congrArg Prod.fst eq
    change a = 0x31000000#64 + BitVec.ofNat 64 i.val at addr
    rw [addr, BitVec.toNat_add]
    change 0x30000000 ≤ (0x31000000 + i.val % 2^64) % 2^64 ∧ (0x31000000 + i.val % 2^64) % 2^64 < 0x32000000
    omega

theorem program_below_arena {a : BitVec 64} (h : InProgram a) : a.toNat < 0x32000000 :=
  (program_range h).2

private theorem apart_of_valid {r : RamState} {read : List MemoryRegion} {capacity extra caller}
    (sep : MemorySeparation r read [InPlace.outputRegion r capacity] 2976 extra)
    (sp : (r.regValue .rsp).toNat + 8 = caller) (upper : 8 ≤ extra)
    {a : BitVec 64} (inside : inRange ((r.regValue .r8).toNat, capacity) a.toNat ∨
      ((r.regValue .rsp).toNat - 2976 ≤ a.toNat ∧ a.toNat < caller) ∨
      inRange (0x32000000, 0x1000) a.toNat) : ¬ InProgram a := by
  intro prog
  rcases inside with out | stack | arena
  · apply sep.2.2.2 (InPlace.outputRegion r capacity) (by simp) a out (.inl prog)
  · apply sep.2.2.2 (Stack.region r 2976 extra) (.head _) a _ (.inl prog)
    simp only [MemoryRegion.Contains, Stack.region]
    omega
  · have below := program_below_arena prog
    exact (Nat.not_le_of_lt below) arena.1

/-- No byte that the matched raw operation permits the wrapper to overwrite is an
extracted text or rodata byte, for either operation and arbitrary valid arguments. -/
theorem footprint_avoids_program (w : Wrapper) (args : (Crypto.operation w).1)
    {e : Edge} {ret r} (v : Crypto.EntryView e.after r)
    (image : (Crypto.operation w).2.image = .aesGcm)
    (call : CryptoCall .aesGcm e ret) (entry : e.after.RIP.toNat = (Crypto.operation w).2.entry)
    (valid : (Crypto.operation w).2.valid r args) {a : BitVec 64}
    (inside : w.writeFootprint (CryptoImage.aesGcm.output e.after) (reg e.after .rsp)
      (reg e.before .rsp) a.toNat) : ¬ InProgram a := by
  have sp : (r.regValue .rsp).toNat + 8 = reg e.before .rsp := by rw [v.registers]; exact call.stack
  cases w <;> try contradiction
  case openGcm =>
    apply apart_of_valid valid.separation sp (by decide)
    have pc : e.after.RIP.toNat = 0x30001240 := entry
    simpa [Wrapper.writeFootprint, Wrapper.mayWrite, Wrapper.stackBudget, Wrapper.arena,
      CryptoImage.output, pc, reg, ← v.registers, valid.lengthArgumentMatchesBuffer] using inside
  case sealGcm =>
    apply apart_of_valid valid.separation sp (by decide)
    have pc : e.after.RIP.toNat = 0x30001380 := entry
    simpa [Wrapper.writeFootprint, Wrapper.mayWrite, Wrapper.stackBudget, Wrapper.arena,
      CryptoImage.output, pc, reg, ← v.registers, valid.lengthArgumentMatchesBuffer] using inside

/-- A RAM effect whose written addresses respect the invocation's footprint keeps
the complete immutable image. The same argument includes same-value stores. -/
theorem program_after {r t : RamState} {e : X86Proofs.Effect} {inside : Nat → Prop}
    (loaded : ProgramLoaded r) (step : e.Holds r t)
    (writes : ∀ w ∈ e.writes, ∀ a, w.component.Covers a → inside a.toNat)
    (apart : ∀ a : BitVec 64, inside a.toNat → ¬ InProgram a) : ProgramLoaded t := by
  intro a b member
  rw [step.agrees.byte]
  · exact loaded a b member
  · intro c hc hit
    rcases X86Proofs.Effect.mem_components.mp hc with ⟨w, hw, rfl⟩ | ⟨_, rfl⟩ | rfl
    · exact apart a (writes w hw a hit) ⟨b, member⟩
    · exact hit
    · exact hit

end ProvableZdr.Gate.CryptoBridge.AesGcm
