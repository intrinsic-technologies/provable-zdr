import ProvableZdr.Llama2c.Parts.Checkpoint.AfterFopenPathApart.Walk

namespace ProvableZdr.Llama2c.Parts.Checkpoint

/-- No interior state of the reader's `fopen` runs `__lockfile` or
    `__unlockfile` (the `fopen` case of `checkpointNoLockfile`, where `rdi` is
    the pathname). Proof: `fopen`'s direct-call closure (`open`, `__fdopen`, `malloc`,
    `__ofl_add`) has no `FLOCK` site and its indirect calls only target fixed lists. -/
theorem checkpointFopenNoLockfile {l : Composition.Launch} :
    Llama2c.ReadCheckpoint.CheckpointReadObligations.checkpointFopenNoLockfileType l := by
  intro a v ds x t outer pre entry p y u inside run
  have mem := ((AfterFopenPathApart.memberAt pre entry inside).running run).fn
  constructor
  · intro eqn
    rw [eqn] at mem
    exact (by decide +kernel : ¬ AfterFopenPathApart.fopenCertificate.Member "__lockfile") mem
  · intro eqn
    rw [eqn] at mem
    exact (by decide +kernel : ¬ AfterFopenPathApart.fopenCertificate.Member "__unlockfile") mem

end ProvableZdr.Llama2c.Parts.Checkpoint
