import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SeedModelForkPhase
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SeedModelStore
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SeedModelRequest
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SeedModelParse
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Fork

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedModelProof
open Spec Spec.Gate LinuxUser Files Contracts.Reply

/-- The stored plaintexts and the fork request decode the same complete record list.
Their monitor witnesses identify the LOAD key even if a later packet extends the stream. -/
private theorem servingWeights {h keys n i req weights}
    (serving : cls (cutMon h).session.phase = .serving keys n)
    (request : ChildFds.ForkRequest h i req weights) : modelBytes (cutMon h).session = weights.toList := by
  obtain ⟨secret,keys',tail,witness,forkPacket,_⟩ := forkPacket request
  obtain ⟨g,invariant,wit⟩ := Written.monAcct_all h
  rcases invariant with done_ | ⟨cs,recordsAt,stage,account⟩
  · rw [serving] at done_; cases done_
  rw [serving] at stage account
  obtain ⟨kw,afterLoad,afterWeights,w,loaded,loop,_⟩ := stage
  have all := recordsAt .empty
  simp only [ByteArray.append_empty] at all
  obtain ⟨sk,key,storedPacket⟩ := packet loaded loop wit all
  cases witnessUnique witness key
  obtain ⟨_,_,same⟩ := parsedUnique storedPacket forkPacket
  rw [← same]
  exact account kw afterLoad afterWeights w loaded (by simpa using loop [])

theorem checkpointAtFork {h s w tid pre fork tail i req weights}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (birth : ForkAt h tid pre fork tail i req weights) : FileData fork.after 7 weights.toList := by
  obtain ⟨⟨v,before⟩,facts⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.Archive
    ProvableZdr.Gate.Proof.Sub.ChildExecPath.source_at_cut) inv src birth.split
  obtain ⟨v',after_⟩ := Contracts.Reply.after_edge inv birth.split
  have forkStep := reached_edge_step inv.reached (show fork ∈ h by simp [birth.split])
  have archive := src.past birth.split
  have held := archive.2 before forkStep
  have post : SourceFacts (pre ++ [fork]) fork.after :=
    ⟨held.1,held.2,History.EarlierAt.snoc (A := Held) facts.past archive.1 archive.2⟩
  obtain ⟨args,n,call,positive,_⟩ := birth.returned
  obtain ⟨keys,j,phase⟩ := observedForkPhase installed (monAt installed pre) fork call positive
    (by simpa [monAt,monitor,List.foldl_append] using after_.endpoint.monitor)
  have serving : cls (cutMon (pre ++ [fork])).session.phase = .serving keys j := by
    simpa [cutMon,monAt,monitor,List.foldl_append] using phase
  have tracked : Tracked (cls (monAt installed (pre ++ [fork])).session.phase) := by
    change Tracked (cls (cutMon _).session.phase)
    rw [serving]; trivial
  have model := storedAt after_ post tracked
  have flat : stored (monAt installed (pre ++ [fork])) = modelBytes (cutMon (pre ++ [fork])).session := by
    change stored (cutMon (pre ++ [fork])) = _
    simp only [stored,serving]
  rwa [flat,servingWeights serving birth.request] at model

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedModelProof
