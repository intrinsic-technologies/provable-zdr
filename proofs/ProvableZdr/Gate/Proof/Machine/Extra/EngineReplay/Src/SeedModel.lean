import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SeedModelCarry
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SeedModelFork
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.ExecFiles
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SeedStep
import ProvableZdr.Gate.Proof.Sub.ChildExec.ExecCwd
import ProvableZdr.Gate.Contracts.Launch.ExecStateCheckpoint

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate LinuxUser LinuxUserPrelude Files

/-- The monitor's successful positive fork occurs after it has accounted for every
checkpoint chunk. The fork request identifies those same plaintexts. -/
theorem seedModelAtFork {h s w tid pre fork tail i req weights}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (birth : ForkAt h tid pre fork tail i req weights) : FileData fork.after 7 weights.toList :=
  SeedModelProof.checkpointAtFork inv src birth

/-- From the child's birth until its pending exec, PID 1 cannot reopen or write the model. -/
theorem seedModelBeforeExec {h s w u es answers tid pre fork tail i req weights}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (accepted : Engine.step P s (.reply answers) = .next u es)
    (hit : executed ⟨s,.reply answers,u,es⟩ tid = true)
    (birth : ForkAt h tid pre fork tail i req weights) (data : FileData fork.after 7 weights.toList) :
    FileData s 7 weights.toList :=
  SeedModelProof.throughSetup inv src accepted hit birth data

/-- The exec preserves the model pages present at its source. Their existence forces
metadata for inode 7 by the allocation cursor bound. The initial tree and its
per-edge file frames supply the tokenizer and the two directory entries. -/
theorem seedModelLayout {h s w u es answers tid b pre fork tail i req weights}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (accepted : Engine.step P s (.reply answers) = .next u es)
    (hit : executed ⟨s,.reply answers,u,es⟩ tid = true) (_origin : Origin h s b)
    (birth : ForkAt h tid pre fork tail i req weights) : ExecFileLayout u tid (weights.toList.drop Llama2c.hdrLen) := by
  let e : Edge := ⟨s,.reply answers,u,es⟩
  have data := seedModelBeforeExec inv src accepted hit birth (seedModelAtFork inv src birth)
  have frame := execInodesOfSource inv src accepted hit
  have stepFiles := execFilesOfSource inv src accepted hit
  have quiet : UnchangedModel e := ⟨congrArg (fun fs : FileSystem => fs.contents.get? 7) frame.tree.symm,
    fun _ found _ mem off lt => (frame.bytes _ (Quiet.Handlers.mem_pages_of_get found mem) off lt).symm⟩
  obtain ⟨pages,lookup,_⟩ := id data
  obtain ⟨md,found⟩ : ∃ md, s.external.fileSystem.metadata.get? 7 = some md := by
    cases row : s.external.fileSystem.metadata.get? 7 with
    | some md => exact ⟨md,rfl⟩
    | none =>
      have bound := src.extra.modelCursor.refs.tree.contents 7 (Std.TreeMap.mem_keys.mpr
        (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some lookup)))
      rw [src.extra.modelCursor.absent row] at bound
      exact (Nat.lt_irrefl _ bound).elim
  have atExec : u.external.fileSystem.metadata.get? 7 = some md := by rw [frame.tree,found]
  have attrs := src.machine.file7.metadata md found
  have cwd := ChildTrack.exec_rootCwd (e := e) inv src.machine src.extra.childTrack rfl accepted hit
    Sub.ChildExec.exec_caller_fs
  obtain ⟨_,_,_,_,_,_,_,_,_,loop,_⟩ := birth.request
  have header := (launch_weights_of_loop (by simpa only [List.append_nil] using loop [])).1
  refine Files.exec_file_layout (e := e) (.snoc inv.reached accepted) ?_ cwd
    ⟨md,atExec,attrs.tmpfs,(execModelFeatures inv src accepted hit md atExec).2,attrs.maximum⟩ ?_
  · intro x mem
    rcases List.mem_append.mp mem with prior | last
    · exact (inv.edges x prior).files
    · cases List.mem_singleton.mp last; exact stepFiles
  · rw [← header]
    exact Files.checkpoint_data_after quiet data

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
