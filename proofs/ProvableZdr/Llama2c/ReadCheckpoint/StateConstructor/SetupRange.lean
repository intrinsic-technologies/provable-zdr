import ProvableZdr.Llama2c.Musl.Stdio.FwritexSetup
import ProvableZdr.Mallocng.Layout

namespace ProvableZdr.Llama2c.ReadCheckpoint.StateConstructor
open X86 X86Proofs LinuxUser LinuxUserProofs Musl.Stdio Mallocng

/-- Classify every store in __fwritex's setup as a stack word or a subfield of stderr. -/
theorem setupRange {c : Call} (eq : Fwritex.fp c=stderr) {r} (mem : r∈Fwritex.setupWrites c) :
    (∃ k, k≤48 ∧ r=(c.rsp-BitVec.ofNat 64 k,8)) ∨ Within r (stderr,Musl.Stdio.fileBytes) := by
  rcases List.mem_append.mp mem with saved|mode
  · obtain ⟨⟨i,_⟩,_,rfl⟩ := List.mem_map.mp saved
    exact .inl ⟨8*i.val,by have := i.isLt;omega,rfl⟩
  · split at mode
    · simp only [Fwritex.modeWrites,List.mem_cons,List.not_mem_nil,or_false] at mode
      rcases mode with rfl|rfl|rfl|rfl|rfl|rfl
      · exact .inl ⟨48,by decide,rfl⟩
      all_goals rw [eq];exact .inr (by unfold Within;decide +kernel)
    · contradiction

end ProvableZdr.Llama2c.ReadCheckpoint.StateConstructor
