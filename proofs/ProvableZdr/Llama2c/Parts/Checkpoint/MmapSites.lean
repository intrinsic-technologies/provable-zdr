import ProvableZdr.Llama2c.Parts.Checkpoint.MmapSites.Return

namespace ProvableZdr.Llama2c.Parts.Checkpoint

open Llama2c.ReadCheckpoint.CheckpointSiteStages MmapSites

private theorem forgetCount {n t u} (walk : ReopenEntry.CountedWalk n t u) : ReaderWalk t u := by
  induction walk with
  | done => exact .done _
  | next fn loc writes step _ ih => exact .next fn loc writes step ih

/-- Replay mmap and b20/b21, constructing the weights boundary or stopping at b27. -/
theorem checkpointMmapSites : LocalRules → Segment mmapEntry (Either weights (diagnostic 27)) := by
  rintro rules l ds ⟨x,t,ds0,H0,c,a,atX,map,mem,ret,regs,ly,entered,header,fd,length,source⟩ _
  rw [mem] at entered
  have input : Input l ds0 c a x.machine :=
    ⟨map,mem,regs,ly,header,fd,length,source,initialCtrl atX entered,
      mem ▸ atX.frame.checkpointMmapForeign,mem ▸ atX.frame.kernel.fileSystem,atX.reads,atX.tidWord⟩
  apply fromMmap rules atX ⟨⟨rfl,mem.symm⟩,map.ready⟩ ret regs (mem ▸ ly.sentinels') entered
  intro q y o rs post frame sent ag run only tail live
  obtain ⟨n,last,k,_,walk,finish⟩ := readerReturn rules input post frame sent ag run only
  apply walkSites (pin:=Stop) last k _ tail (ConfigSites.prefixStart frame ag run only) (forgetCount walk) (.refl _) live
  intro ds z m vm time
  rcases finish with ok | fail
  · exact Or.inl (ok vm time).2
  · exact Or.inr (fail.2 vm time).2

end ProvableZdr.Llama2c.Parts.Checkpoint
