import ProvableZdr.Llama2c.Parts.Checkpoint.FopenSites.Walk

namespace ProvableZdr.Llama2c.Parts.Checkpoint

open Llama2c.ReadCheckpoint.CheckpointSiteStages

/-- Replay fopen including the FILE malloc, then enter the first fread or b25. -/
theorem checkpointFopenSites : LocalRules → Segment fopenEntry (Either (headerEntry .magic) (diagnostic 25)) := by
  rintro rules l ds ⟨ds0,H0,a,v,x,t,atX,ctx,regs,pre,pc,enter,shape,path,src⟩ _
  let returned : Pin := fun _ q => ∃ y o rs, FopenSites.Returned l ds0 H0 a q y o rs
  apply ConfigSites.bind (mid:=returned)
  · exact FopenSites.callSites rules atX ctx regs pre pc enter shape path returned
      (fun hit => ⟨_,_,_,hit⟩)
  · rintro p ⟨y,o,rs,hit⟩
    have ctrl := FopenSites.fopenControl atX enter
    by_cases h : word o.values 0 = 0
    · exact FopenSites.nullSites rules atX ctx regs pre shape ctrl hit h
    · exact FopenSites.successSites rules atX ctx regs pre shape src ctrl hit h

end ProvableZdr.Llama2c.Parts.Checkpoint
