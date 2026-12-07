import ProvableZdr.Llama2c.Parts.Checkpoint.AfterFopenPathApart.Path

namespace ProvableZdr.Llama2c.Parts.Checkpoint

/-- For the actual FILE malloc from `afterFopenMalloc`, `ReaderFopenContext`
    identifies the pathname word in its keep list. Apply `p.heap.keepAfter`
    to that word to obtain separation from every region of `p.J`. -/
theorem afterFopenPathApart {l : Composition.Launch} :
    Llama2c.ReadCheckpoint.CheckpointReadObligations.afterFopenPathApartType l :=
  @AfterFopenPathApart.fileMallocPathApart l

end ProvableZdr.Llama2c.Parts.Checkpoint
