import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointReadObligations
import ProvableZdr.Llama2c.Parts.Checkpoint.AfterFopenMalloc.AfterFopenMalloc

namespace ProvableZdr.Llama2c.Parts.Checkpoint

/-- Companion of `afterFopen`: at the `fopen` return with a FILE, the actual
    FILE malloc `p` of this call (`p.a = a`, `p.openResult nominal o log` for its own log, tight
    post `p.heap` at depth 720), its mapped owner, and the `.fileOpen` frame at `p.J`.
    Proof: replay the nested malloc inside the `fopen` interior carried by
    `ret` (indexed nested-call replay): `checkpointMallocReceiptAtRet` gives the
    tight post and the mapped owner at the nested RET (`FileOwner.ofReturn`); relate
    that receipt to the outer output, log and recorded heap; then rebuild the frame
    as `afterFopen` does for `H = p.J`. -/
theorem afterFopenMalloc {l : Composition.Launch} :
    Llama2c.ReadCheckpoint.CheckpointReadObligations.afterFopenMallocType l :=
  AfterFopenMalloc.afterFopenMallocLog

end ProvableZdr.Llama2c.Parts.Checkpoint
