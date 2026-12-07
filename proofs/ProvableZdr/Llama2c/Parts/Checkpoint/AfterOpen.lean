import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointReadObligations
import ProvableZdr.Llama2c.Parts.Checkpoint.AfterOpen.OpenFrame

namespace ProvableZdr.Llama2c.Parts.Checkpoint

/-- The reader chain supplies the entry frame and call witnesses. -/
theorem afterOpen {l : Composition.Launch} :
    Llama2c.ReadCheckpoint.CheckpointReadObligations.afterOpenType l := by
  intro ds0 H0 c v ds ds' x y t outer o rs frame pre flags path regs extra entry post opened
    pre' ex atY noEntry store physical kernel
  exact OpenFrame.afterOpen_of_inodes_path frame pre flags path regs entry post opened
    pre' ex atY noEntry store physical kernel extra.unmapped extra.pathBytes

end ProvableZdr.Llama2c.Parts.Checkpoint
