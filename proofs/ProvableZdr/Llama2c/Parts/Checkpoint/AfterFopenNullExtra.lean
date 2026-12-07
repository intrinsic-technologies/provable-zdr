import ProvableZdr.Llama2c.Parts.Checkpoint.AtFopenExtra.Fopen

namespace ProvableZdr.Llama2c.Parts.Checkpoint

/-- `fopen` returning NULL keeps `ReaderExtra`.

    Proof: as for `afterFopenExtra`, on the NULL return. -/
theorem afterFopenNullExtra {l : Composition.Launch} :
    Llama2c.ReadCheckpoint.CheckpointReadObligations.afterFopenNullExtraType l := by
  intro ds0 H a v ds ds' x y t outer o rs frame extra pre ctx regs _ post _ _ _ _ _ store _ _
  rw [← store]
  exact AtFopenExtra.fopenExtra frame extra pre ctx regs post

end ProvableZdr.Llama2c.Parts.Checkpoint
