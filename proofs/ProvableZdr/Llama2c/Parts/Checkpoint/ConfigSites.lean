import ProvableZdr.Llama2c.Parts.Checkpoint.ConfigSites.Header

namespace ProvableZdr.Llama2c.Parts.Checkpoint

open Llama2c.ReadCheckpoint.CheckpointSiteStages

/-- Read magic, version and config, stopping on a short count or at the classifier fread. -/
theorem checkpointConfigSites : LocalRules → Segment (headerEntry .magic) (Either (headerEntry .classifier) (diagnostic 24)) :=
  ConfigSites.segment

end ProvableZdr.Llama2c.Parts.Checkpoint
