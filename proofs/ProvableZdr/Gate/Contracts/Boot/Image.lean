import ProvableZdr.Gate.Proof.BootModel
import ProvableZdr.Gate.LinuxLemmas.Loader

namespace ProvableZdr.Gate.Qemu
open Spec Spec.Gate LinuxUser LinuxUserPrelude Loader

/-- Link-time PT_LOAD metadata from the release. The byte function uses the same
chunked ELF as the frozen statement and covers offsets outside PT_LOAD as well. -/
def image : Executable where
  size := 359504
  byte := fun offset => (Elf.byte? gateElf offset).getD 0
  type := 2
  machine := 62
  entry := 0x400000
  phoff := 64
  phnum := 13
  executableStack := false
  loads := [
    ⟨5, 0x1000, 0x100000, 0x1ce9f, 0x1ce9f, 4096⟩,
    ⟨4, 0x1e000, 0x200000, 0x4598, 0x4598, 4096⟩,
    ⟨6, 0, 0x300000, 0, 0x11000, 4096⟩,
    ⟨5, 0x23000, 0x400000, 0x698f, 0x698f, 4096⟩,
    ⟨4, 0x2a000, 0x407000, 0x318, 0x318, 4096⟩,
    ⟨6, 0, 0x408000, 0, 0x14c728, 4096⟩,
    ⟨5, 0x2b000, 0x20000000, 0x1c1cd, 0x1c1cd, 4096⟩,
    ⟨4, 0x48000, 0x21000000, 0x1368, 0x1368, 4096⟩,
    ⟨6, 0, 0x22000000, 0, 0x1000, 4096⟩,
    ⟨5, 0x4a000, 0x30000000, 0xaaaf, 0xaaaf, 4096⟩,
    ⟨4, 0x55000, 0x31000000, 0x1250, 0x1250, 4096⟩,
    ⟨6, 0, 0x32000000, 0, 0x1000, 4096⟩]

theorem read_image : readExecutable gateElf = .ok image := by rfl

/-- The gate ELF has no `PT_INTERP`: the loader opens no interpreter for it (lean-x86). -/
theorem image_static : image.interpreterHeader = none := rfl

/-- A file mapping shows the file's own bytes (`readExecutable` leaves `mappedByte` as `byte`). -/
theorem image_mappedByte : image.mappedByte = image.byte := rfl

/-- The gate loads at no bias, and the loader's `shift` (`add64`) leaves each of its segments in place. -/
theorem loads_unshifted (choice : Loader.Choice) : ∀ seg ∈ image.loads, seg.shift (bias image choice) = seg := by
  rw [LinuxUserProofs.VM.bias_eq_zero (by decide : image.type ≠ ET_DYN)]
  intro seg mem
  simp only [image, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with h | h | h | h | h | h | h | h | h | h | h | h <;> subst seg <;>
    simp [LoadSegment.shift, add64, wordModulus]

/-- The loader maps the gate's segments as they are linked (`loads_unshifted`). -/
theorem foldl_unshifted (choice : Loader.Choice) (im : Loader.Image) :
    image.loads.foldl (fun im seg => mapSegment image im (seg.shift (bias image choice))) im =
      image.loads.foldl (mapSegment image) im :=
  LinuxLemmas.foldl_shift_eq _ im (loads_unshifted choice)

theorem possible : qemuBoot.choice.Possible image := by decide +kernel

end ProvableZdr.Gate.Qemu
