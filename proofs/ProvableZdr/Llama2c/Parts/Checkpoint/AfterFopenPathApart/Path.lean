import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointReadObligations

namespace ProvableZdr.Llama2c.Parts.Checkpoint.AfterFopenPathApart

open Composition Composition.Concrete Llama2c.ReadCheckpoint.FileReader Llama2c.ReadCheckpoint.CheckpointReadObligations

/-- Project the pathname keep entry from this allocation's own postcondition. -/
theorem fileMallocPathApart {l : Launch} {ds0 H0} (p : FileMalloc l)
    (context : ReaderFopenContext l ds0 H0 p.a) : ReaderPathApart l ds0 p.J := by
  obtain ⟨_, _, contextEq⟩ := context
  have kept : (reg (atPrefix l ds0) .rdi, 8) ∈ p.a.keep := by
    rw [contextEq]
    exact List.mem_cons_self
  intro range member
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp member
  exact (p.heap.keepAfter _ kept).1 r hr

end ProvableZdr.Llama2c.Parts.Checkpoint.AfterFopenPathApart
