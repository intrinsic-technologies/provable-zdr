import ProvableZdr.Gate.Contracts.CallSetup.Loaded
import X86Proofs.Program.ImageSections

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUser.Loader X86 X86.UserProcess X86Proofs Prelude

private theorem map_both {ram : Machine.Ram} {s t : ImageSection}
    (sl : s.address.toNat + s.bytes.size ≤ 2^64) (tl : t.address.toNat + t.bytes.size ≤ 2^64)
    (one : ∀ a b, s.fetchByte a = some b → ram[a]? = some b)
    (two : ∀ a b, t.fetchByte a = some b → ram[a]? = some b) :
    ∀ a b, (a,b) ∈ ImageSections.toCodeMap [s,t] → ram[a]? = some b := by
  intro a b mem
  simp only [ImageSections.toCodeMap, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.mem_append] at mem
  exact mem.elim (fun h => one _ _ (ImageSection.fetchByte_of_mem_toCodeMap sl h))
    (fun h => two _ _ (ImageSection.fetchByte_of_mem_toCodeMap tl h))

theorem hkdf_loaded {r : Machine.RamState} (data : immutable r.external) : Hkdf.Spec.Program.ProgramLoaded r := by
  apply map_both (s := ⟨Hkdf.Spec.Program.Extracted.textAddress, Hkdf.Spec.Program.Extracted.textBytes⟩)
    (t := ⟨Hkdf.Spec.Program.Extracted.rodataAddress, Hkdf.Spec.Program.Extracted.rodataBytes⟩) (by decide +kernel) (by decide +kernel)
  · apply section_fetch data _ ⟨5, 0x2b000, 0x20000000, 0x1c1cd, 0x1c1cd, 4096⟩
    · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
    · rfl
    · rfl
    · decide +kernel
    · exact hkdf_text
  · apply section_fetch data _ ⟨4, 0x48000, 0x21000000, 0x1368, 0x1368, 4096⟩
    · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
    · rfl
    · rfl
    · decide +kernel
    · exact hkdf_rodata

theorem aes_loaded {r : Machine.RamState} (data : immutable r.external) : AesGcm.Spec.Program.ProgramLoaded r := by
  apply map_both (s := ⟨AesGcm.Spec.Program.Extracted.textAddress, AesGcm.Spec.Program.Extracted.textBytes⟩)
    (t := ⟨AesGcm.Spec.Program.Extracted.rodataAddress, AesGcm.Spec.Program.Extracted.rodataBytes⟩) (by decide +kernel) (by decide +kernel)
  · apply section_fetch data _ ⟨5, 0x4a000, 0x30000000, 0xaaaf, 0xaaaf, 4096⟩
    · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
    · rfl
    · rfl
    · decide +kernel
    · exact aes_text
  · apply section_fetch data _ ⟨4, 0x55000, 0x31000000, 0x1250, 0x1250, 4096⟩
    · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
    · rfl
    · rfl
    · decide +kernel
    · exact aes_rodata

end ProvableZdr.Gate.Proof.CallSetup
