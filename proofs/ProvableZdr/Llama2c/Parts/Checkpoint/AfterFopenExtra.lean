import ProvableZdr.Llama2c.Parts.Checkpoint.AtFopenExtra.Fopen

namespace ProvableZdr.Llama2c.Parts.Checkpoint

/-- `fopen` returning a FILE keeps `ReaderExtra`.

    Proof: The `fopen` footprint is its stack window below `sp0 - 96` and the heap (the FILE malloc); the path word is above `sp0 + 992` and outside the heap. The heap growth maps no file page (`InodesUnmapped.afterHeap`), and `open` only adds a descriptor. -/
theorem afterFopenExtra {l : Composition.Launch} :
    Llama2c.ReadCheckpoint.CheckpointReadObligations.afterFopenExtraType l := by
  intro ds0 H a v ds ds' x y t outer o rs frame extra pre ctx regs _ post _ _ _ _ _ store _ _
  rw [← store]
  exact AtFopenExtra.fopenExtra frame extra pre ctx regs post

end ProvableZdr.Llama2c.Parts.Checkpoint
