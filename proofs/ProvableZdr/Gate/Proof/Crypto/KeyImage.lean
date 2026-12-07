import ProvableZdr.Gate.Proof.Crypto.KeyAccess

namespace ProvableZdr.Gate.Proof.Crypto
open X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.Bridge
open CryptoBridge Spec Spec.Gate Prelude
attribute [local instance] bodyBindings

/-- Both linked read-only sections lie between the start of text and the allocator's
writable segment. The wider interval lets the same separation proof cover both. -/
def imageBand (w : Wrapper) (a : Nat) : Prop := w.text.base ≤ a ∧ a < w.arena.1

private theorem sectionBounds {s : ImageSection} {a : BitVec 64} {b}
    (low : s.address.toNat+s.bytes.size ≤ 2^64) (read : s.fetchByte a = some b) :
    s.address.toNat ≤ a.toNat ∧ a.toNat < s.address.toNat+s.bytes.size := by
  have off : (a-s.address).toNat < s.bytes.size := by
    by_cases h : (a-s.address).toNat < s.bytes.size
    · exact h
    · simp only [ImageSection.fetchByte, Bytes.Chunked.get?, h, ↓reduceIte, reduceCtorEq] at read
  rw [BitVec.toNat_sub] at off
  have := a.isLt
  have := s.address.isLt
  omega

private theorem sectionsBounds {first second : ImageSection} {a b lo hi}
    (limits : hi ≤ 2^64 ∧ lo ≤ first.address.toNat ∧ first.address.toNat+first.bytes.size ≤ hi ∧
      lo ≤ second.address.toNat ∧ second.address.toNat+second.bytes.size ≤ hi)
    (read : ImageSections.fetchByte [first, second] a = some b) : lo ≤ a.toNat ∧ a.toNat < hi := by
  rcases limits with ⟨_, _, _, _, _⟩
  cases one : first.fetchByte a with
  | some v => have := sectionBounds (by omega) one; omega
  | none =>
    have two : second.fetchByte a = some b := by simpa [ImageSections.fetchByte, one] using read
    have := sectionBounds (by omega) two
    omega

private theorem p256Bounds {a : BitVec 64} {b : UInt8}
    (h : P256.Spec.Program.Extracted.programSections.fetchByte a = some b) :
    0x100000 ≤ a.toNat ∧ a.toNat < 0x300000 := sectionsBounds (by decide +kernel) h

private theorem hkdfBounds {a : BitVec 64} {b : UInt8}
    (h : (a,b) ∈ Hkdf.Spec.Program.Extracted.programImage) :
    0x20000000 ≤ a.toNat ∧ a.toNat < 0x22000000 :=
  sectionsBounds (by decide +kernel) (Hkdf.Proofs.Common.Machine.programSections_fetchByte_of_mem h)

private theorem outsideImage {e h cursor r im ret} (w : Wrapper) (v : EntryView e.after r)
    (endpoint : Endpoint installed h e.before cursor) (call : CryptoCall im e ret) (fp : Footprint v im)
    {a} (band : imageBand w a) :
    ¬ w.writeFootprint (im.output e.after) (stackPtr e.after).toNat (stackPtr e.after).toNat a := by
  have split : w.arena.1 ≤ 0x408000 ∨ 0x600000 ≤ w.text.base := by cases w <;> decide +kernel
  have budget : w.stackBudget ≤ 4104 := by cases w <;> decide
  have pushed : (stackPtr e.after).toNat + 8 = (stackPtr e.before).toNat := call.stack
  have stack : 0x408000 ≤ (stackPtr e.after).toNat-w.stackBudget ∧ (stackPtr e.before).toNat < 0x600000 := by
    rcases call.callerStack endpoint.refined.machine.dispatcher with h | h <;> rw [h] at pushed ⊢ <;>
      dsimp [Control.phaseSP] at pushed ⊢ <;> omega
  rcases band with ⟨_, _⟩
  rintro (out | stk | arena)
  · have ⟨lower,upper⟩ := fp.outputPlacement a out
    change 0x408000 ≤ a at lower
    change a < 0x408000+0x14c728 at upper
    omega
  · omega
  · exact (Nat.not_le_of_lt (by assumption : a < w.arena.1)) arena.1

/-- Reached instructions observe the original raw code/rodata on both bare machines
and the original executable mappings and bytes in PID 1. -/
theorem KeyReach.images {w im e h cursor r f g n m ret} (key : (operation w).2.image ≠ .aesGcm)
    (v : EntryView e.after r) (reached : Reached installed h e.before) (endpoint : Endpoint installed h e.before cursor)
    (call : CryptoCall im e ret) (fp : Footprint v im)
    (src : KeyCursor (returnBoundary r) v.watch f g n m r (runnerRAM v) e.after)
    {j a p k} (reach : KeyReach (keyBodyTable w key)
      (w.writeFootprint (im.output e.after) (stackPtr e.after).toNat (stackPtr e.after).toNat)
      (returnBoundary r) v.watch r (runnerRAM v) e.after j a p k)
    (full : KeyImageLoaded w r) (small : KeyImageLoaded w (runnerRAM v)) :
    KeyImageLoaded w a ∧ KeyImageLoaded w p ∧
    ExecutableText (LinuxUserProofs.Memory.space k.external) k.external.backing w.text ∧
    SeparateBacking (LinuxUserProofs.Memory.space k.external) := by
  have cells {addr : BitVec 64} (band : imageBand w addr.toNat) := reach.byteOutside src addr (outsideImage w v endpoint call fp band)
  have transport {big little : RamState} (bigLoaded : KeyImageLoaded w big)
      (eq : ∀ addr : BitVec 64, imageBand w addr.toNat → little.external[addr]? = big.external[addr]?) :
      KeyImageLoaded w little := by
    cases w with
    | secretKey | publicKey | sec1 | ecdh =>
      intro a b mem
      exact (eq a (p256Bounds mem)).trans (bigLoaded a b mem)
    | extract | expand =>
      intro a b mem
      exact (eq a (hkdfBounds mem)).trans (bigLoaded a b mem)
    | openGcm | sealGcm => exact False.elim (key rfl)
  have atCall := deploymentAtCall reached endpoint call
  have space := reach.space src
  refine ⟨transport full (fun _ h => (cells h).1), transport small (fun _ h => (cells h).2.1), ?_,
    space ▸ atCall.separate⟩
  intro off less
  have fits : w.text.base+w.text.lengths.size ≤ w.arena.1 ∧ w.arena.1 < 2^64 := by cases w <;> decide +kernel
  let addr := w.text.base + off
  have band : imageBand w addr := ⟨by dsimp [addr]; omega, by dsimp [addr]; omega⟩
  have eq : (BitVec.ofNat 64 addr).toNat = addr := Nat.mod_eq_of_lt (by dsimp [addr]; omega)
  have byte := (cells (addr := BitVec.ofNat 64 addr) (by simpa only [eq] using band)).2.2
  rw [eq] at byte
  obtain ⟨m, page, find, back, perm, read⟩ := atCall.text w off less
  exact ⟨m, page, space ▸ find, back, perm, byte.trans read⟩

end ProvableZdr.Gate.Proof.Crypto
