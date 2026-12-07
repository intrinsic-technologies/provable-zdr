import ProvableZdr.Llama2c.Parts.Checkpoint.TellSites.GameTell

namespace ProvableZdr.Llama2c.Parts.Checkpoint

open LinuxUser LinuxUserProofs Spec Composition Composition.Concrete Composition.CallLegs
open Llama2c.ReadCheckpoint.CheckpointReadObligations
open Llama2c.ReadCheckpoint.CheckpointSiteStages Llama2c.ReadCheckpoint.CheckpointEntryStages

/-- Play the classifier and group-size `fread`s, `fseek` and `ftell`
    (`b10`..`b15`), continuing at `b16` or at `b24`. -/
theorem checkpointTellEntry : LocalRules → ∀ (l : Launch) (D : Nat),
    Continues l toldEntryAt (ReaderBudget.b16 l D) →
    Continues l (diagnosticAt 24) D →
    Continues l (headerEntryAt .classifier) (ReaderBudget.fread4 l D) := by
  intro rules l D told diag ds x t pin
  obtain ⟨ds0,H0,p,pages,n,o,rs,c0,c,atT,ctx,origin,site,owner,cc,apart,
    opened,nz,fst,reads,item,mem,pc,regs,entered,shape,path,gs,source,size,dst,cfg⟩ := pin
  let anchor : TellSites.Anchor l ds0 H0 p pages c0 := ⟨ctx,origin,site,owner,cc,apart,n,o,rs,opened,nz,fst⟩
  have ent := TellSites.enterRead 11 0x40202b c.args c.mem
  cases Option.some.inj (entered.symm.trans ent)
  apply TellSites.classifierGame (a:=anchor) ⟨atT,reads,item,mem,pc,regs,shape,path,gs,source⟩ rules diag size dst cfg
  intro d now y entry loc cls config
  apply TellSites.groupGame entry rules loc diag
  intro _ _ _ _ _ _ _ sought
  apply TellSites.seekGame sought rules
  intro q z mid log v tell atTell
  have args := congrArg Call.args atTell.caller
  change tell.caller.args = v at args
  have run := atTell.running
  rw [←args] at run
  exact TellSites.ftellGame rules atTell.frame atTell.agree run atTell.only atTell.ready atTell.regs.2.1
    atTell.regs.2.2 atTell.pc atTell.path atTell.sent (fun post fr ag run only path sent =>
      told _ _ _ (atTell.pin loc cls config post fr ag run only path sent))

end ProvableZdr.Llama2c.Parts.Checkpoint
