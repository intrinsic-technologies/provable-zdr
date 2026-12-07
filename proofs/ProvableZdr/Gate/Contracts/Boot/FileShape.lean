import ProvableZdr.Gate.Proof.Files.History

namespace ProvableZdr.Gate.Proof.Boot
open Spec Spec.Gate LinuxUser

/-- The first accepted edge has no predecessor from which to recover the
file invariant. The boot image already satisfies the root and size bounds. -/
theorem loaded_file_shape {b s} (loaded : sBoot installed gateElf b = some s) :
    ModelFileShape s.external.fileSystem := by
  rw [(Files.boot_files loaded).1]
  obtain ⟨_, absent, name⟩ := Files.boot_model_absent b.minor
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩
  · intro md hit
    rw [absent] at hit
    contradiction
  · change (bootRoot gateElf 0).tree.contents.toList.foldl
        (fun n kv => n + kv.2.pages.length * BackingStore.pageSize) 0 ≤ rootCapacityBytes
    decide +kernel
  · intro dir lookup entry hit
    rw [lookup, Option.bind_some, hit] at name
    contradiction

end ProvableZdr.Gate.Proof.Boot
