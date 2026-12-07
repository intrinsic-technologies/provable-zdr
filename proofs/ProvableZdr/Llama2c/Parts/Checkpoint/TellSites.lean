import ProvableZdr.Llama2c.Parts.Checkpoint.TellSites.Finish

namespace ProvableZdr.Llama2c.Parts.Checkpoint

open Llama2c.ReadCheckpoint.CheckpointSiteStages

/-- Read classifier and group size, seek and tell, then hand off at b16 or b24. -/
theorem checkpointTellSites : LocalRules → Segment (headerEntry .classifier) (Either told (diagnostic 24)) := by
  intro rules
  apply TellSites.fromClassifier rules
  intro l ds0 H0 p pages first a c ds x entry loc cls cfg
  apply TellSites.groupToSeek entry rules loc
  intro _ _ _ _ _ _ _ sought
  apply TellSites.seekToTellEntry sought rules
  intro q y mid log v tell site
  have args := congrArg Call.args site.caller
  change tell.caller.args = v at args
  have run := site.running
  rw [←args] at run
  exact TellSites.ftellSegment rules site.frame site.agree run site.only site.ready site.regs.2.1
    site.regs.2.2 site.pc site.path site.sent (fun post fr ag run only path sent =>
      Or.inl ⟨_,_,site.pin loc cls cfg post fr ag run only path sent⟩)

end ProvableZdr.Llama2c.Parts.Checkpoint
