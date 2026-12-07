import ProvableZdr.Llama2c.Parts.Checkpoint.PrologueSites.Entry

namespace ProvableZdr.Llama2c.Parts.Checkpoint.PrologueSites
open Llama2c.ReadCheckpoint.CheckpointSiteStages

theorem prologue : LocalRules → Segment checkpoint fopenEntry := by
  rintro rules l ds ⟨here,H,cut⟩ ex tail live
  obtain ⟨x,t,n,vm,_,walk⟩ := startWalk cut here ex
  exact walkSites (fun atVM time => fopenEntryAt_pin (atEntry rules cut here ex atVM time))
    tail vm walk (.refl _) live

end ProvableZdr.Llama2c.Parts.Checkpoint.PrologueSites

namespace ProvableZdr.Llama2c.Parts.Checkpoint

open Llama2c.ReadCheckpoint.CheckpointSiteStages

/-- Reader prologue through the CALL into fopen. -/
theorem checkpointPrologueSites : LocalRules → Segment checkpoint fopenEntry := PrologueSites.prologue

end ProvableZdr.Llama2c.Parts.Checkpoint
