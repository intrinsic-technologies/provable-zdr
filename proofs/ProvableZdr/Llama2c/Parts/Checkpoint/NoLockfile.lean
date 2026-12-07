import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointReadObligations
import ProvableZdr.Llama2c.Parts.Checkpoint.NoLockfile.Prefixes
import ProvableZdr.Llama2c.Parts.Checkpoint.NoLockfile.Replies

namespace ProvableZdr.Llama2c.Parts.Checkpoint

open ProvableZdr.Llama2c.Parts.Checkpoint.NoLockfile

/-- No interior state of the reader's `fseek`, `ftell` or `fclose` call
    runs `__lockfile` or `__unlockfile`, given the call's own precondition
    (`FileCallPre`). (`fread` is excluded, see `checkpointFreadObligations`; `fopen` is
    `checkpointFopenNoLockfile`.) -/
theorem checkpointNoLockfile {l : Composition.Launch} :
    Llama2c.ReadCheckpoint.CheckpointReadObligations.checkpointNoLockfileType l := by
  intro f v ds x t outer fp _ _ _ _ entry fpre p y u inside runU
  cases fpre with
  | fseek _ pre =>
    have ⟨⟨hargs, hmem⟩, hready⟩ := pre
    have ent := entry.enter
    rw [hargs, hmem] at ent
    exact noLockOfPrefix ReadCheckpoint.Fseek.Public.Timer.contract pre (fun _ _ h => h.elim)
      (fun _ _ _ h => h.elim) (fseekReplyOk pre) entry (fseekPrefix hready.entry hready.ret ent)
      inside runU
  | ftell _ pre =>
    have ⟨⟨hargs, hmem⟩, hready⟩ := pre
    have ent := entry.enter
    rw [hargs, hmem] at ent
    exact noLockOfPrefix Musl.Stdio.Ftell.Public.Timer.contract pre (fun _ _ h => h.elim)
      (fun _ _ _ h => h.elim) ftellReplyOk entry (ftellPrefix hready.entry hready.ret ent)
      inside runU
  | fclose pre =>
    have ⟨⟨hargs, hmem⟩, _, hready⟩ := pre
    have ent := entry.enter
    rw [hargs, hmem] at ent
    exact noLockOfPrefix (fcloseTraceContract l.tid) pre (fun _ _ h => h.elim)
      (fun h => by cases h) fcloseReplyOk entry (fclosePrefix hready.start ent)
      inside runU

end ProvableZdr.Llama2c.Parts.Checkpoint
