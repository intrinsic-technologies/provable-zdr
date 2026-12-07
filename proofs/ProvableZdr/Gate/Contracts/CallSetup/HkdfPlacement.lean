import Hkdf.Spec.Program
import X86Proofs.Program.ImageSections

namespace ProvableZdr.Gate.Proof.CallSetup
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
open Prelude X86 Hkdf.Spec.Program

theorem hkdf_outside {a : BitVec 64} (low : a.toNat < 0x20000000) : ¬ InProgram a := by
  rintro ⟨b, mem⟩
  obtain ⟨s, member, cell⟩ := ImageSections.mem_toCodeMap.mp mem
  have bounds : ∀ s ∈ Extracted.programSections,
      0x20000000 ≤ s.address.toNat ∧ s.address.toNat + s.bytes.size ≤ 2^64 := by
    intro sec found
    simp only [Extracted.programSections, List.mem_cons, List.not_mem_nil, or_false] at found
    rcases found with rfl | rfl <;> decide +kernel
  have h := bounds s member
  exact (Nat.not_le_of_gt low) (Nat.le_trans h.1 (ImageSection.contains_of_mem_toCodeMap h.2 cell).1)

private theorem avoids {r : MemoryRegion} (lo : 0x408000 ≤ r.start) (hi : r.start+r.size ≤ 0x554728) :
    r.Avoids (fun addr => InProgram addr ∨ pageTables.Contains addr.toNat) := by
  intro addr hit bad
  obtain ⟨lower,upper⟩ := hit
  rcases bad with im | pt
  · exact hkdf_outside (by omega) im
  · change 0x1000 ≤ addr.toNat ∧ addr.toNat < 0x1000 + 0x2000 at pt
    omega

/-- One or two writes suffice for both SHA-256 wrappers. The numeric checks
are for the actual gate frame, so no executable image or page table can alias it. -/
theorem hkdf_stack_separation {stack : MemoryRegion} {reads : List MemoryRegion}
    (bottom : 0x408000 ≤ stack.start) (top : stack.start+stack.size ≤ 0x554728)
    (apart : ∀ r ∈ reads, r.Disjoint stack) : MemorySeparation #v[stack] reads := by
  refine ⟨?_,?_⟩
  · intro i j ordered
    have a := i.isLt
    have b := j.isLt
    omega
  · intro region mem
    have eq : region = stack := by simpa using mem
    exact eq ▸ ⟨apart,avoids bottom top⟩

theorem hkdf_write_separation {out stack : MemoryRegion} {reads : List MemoryRegion}
    (stackLo : 0x408000 ≤ stack.start) (order : stack.start+stack.size ≤ out.start)
    (outHi : out.start+out.size ≤ 0x554728)
    (apart : ∀ r ∈ reads, r.Disjoint out ∧ r.Disjoint stack) : MemorySeparation #v[out,stack] reads := by
  have os : out.Disjoint stack := by
    intro a ⟨lo,_⟩ ⟨_,hi⟩
    omega
  refine ⟨?_,?_⟩
  · intro i j ordered
    have io : i.val = 0 := by have := i.isLt; have := j.isLt; omega
    have js : j.val = 1 := by have := i.isLt; have := j.isLt; omega
    obtain rfl : i = 0 := Fin.ext io
    obtain rfl : j = 1 := Fin.ext js
    exact os
  · intro region mem
    have cases' : region = out ∨ region = stack := by simpa using mem
    rcases cases' with rfl | rfl
    · exact ⟨fun r h => (apart r h).1,avoids (by omega) outHi⟩
    · exact ⟨fun r h => (apart r h).2,avoids stackLo (by omega)⟩

end ProvableZdr.Gate.Proof.CallSetup
