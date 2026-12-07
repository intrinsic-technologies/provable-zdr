import ProvableZdr.Gate.Proof.Files.BootReferences

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser

theorem BoundedTree.mono {a b fs} (h : BoundedTree a fs) (le : a ≤ b) : BoundedTree b fs := by
  refine ⟨fun k hk => Nat.lt_of_lt_of_le (h.contents k hk) le,
    fun k hk => Nat.lt_of_lt_of_le (h.metaKeys k hk) le,?_⟩
  intro p hp
  obtain ⟨small,parent,entries⟩ := h.dirs p hp
  exact ⟨Nat.lt_of_lt_of_le small le,Nat.lt_of_lt_of_le parent le,
    fun e he id got => Nat.lt_of_lt_of_le (entries e he id got) le⟩

end ProvableZdr.Gate.Proof.Files
