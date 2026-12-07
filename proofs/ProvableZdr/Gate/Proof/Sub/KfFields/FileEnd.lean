import LinuxUserProofs.Process.FileEndPair
import ProvableZdr.Gate.Proof.Machine.Defs
import ProvableZdr.Gate.Contracts.CallSetup.Joint

namespace ProvableZdr.Gate.Proof.Sub.KfFields
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.EngineProjection

/-- The successful launch includes the joint checkpoint in the projected child
filesystem. Projection changes descriptor ownership and leaves the inode tree intact. -/
theorem file7_end_at_joint_launch {b req weights run loaded joint}
    (launch : runqLaunch gateElf b req weights run loaded) (started : run.jointStart = some joint) :
    fileEndFacts joint.external 7 = (false, some weights.toList.length) := by
  obtain ⟨shape,_,observed⟩ := launch
  rw [started] at observed
  obtain ⟨projected,projectedAt,_,files,_⟩ := observed
  have same : projected.external.fileSystem = joint.external.fileSystem := by
    unfold projectStart at projectedAt
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at projectedAt
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,rfl⟩ := projectedAt
    rfl
  obtain ⟨md,pages,metadata,_,tmp,rest⟩ := files.regular 7 (Llama2c.ckptBytes _) (Or.inl ⟨rfl,rfl⟩)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,contents,_,_⟩ := rest
  have known : fileEndFacts projected.external 7 =
      (false, some (Llama2c.ckptBytes (weights.toList.drop Llama2c.hdrLen)).length) := by
    simp only [fileEndFacts,metadata,Option.any_some,tmp,contents,Option.bind_some]
    rfl
  rw [←congrArg List.length shape] at known
  simpa only [fileEndFacts,same] using known

private def endSize (k : KernelData) := (fileEndFacts k 7).2

private theorem tmpfs_end {k : KernelData} (facts : Files.File7 k) : (fileEndFacts k 7).1 = false := by
  unfold fileEndFacts
  cases row : k.fileSystem.metadata.get? 7 with
  | none => rfl
  | some md => simp only [Option.any_some,(facts.metadata md row).tmpfs]; rfl

/-- A different endpoint size implies an edge departing from the launch size.
The source of the witnessed edge still has that known size. -/
theorem file7_end_or_departing_writer {b req weights run loaded joint finish tail}
    (launch : runqLaunch gateElf b req weights run loaded) (started : run.jointStart = some joint)
    (path : CallSetup.DispatcherPath joint tail finish) (frames : ∀ e ∈ tail, OnlyModelFile e)
    (target : Files.File7 finish.external) :
    fileEndFacts finish.external 7 = (false, some weights.toList.length) ∨
      ∃ e ∈ tail, ModelWriter e ∧ (fileEndFacts e.before.external 7).2 = some weights.toList.length ∧
        (fileEndFacts e.before.external 7).2 ≠ (fileEndFacts e.after.external 7).2 := by
  let want := some weights.toList.length
  by_cases same : endSize finish.external = want
  · exact .inl (Prod.ext (tmpfs_end target) same)
  right
  have first {s u es} (walk : CallSetup.DispatcherPath s es u) (old : endSize s.external = want)
      (changed : endSize u.external ≠ want) (bounded : ∀ e ∈ es, OnlyModelFile e) :
      ∃ e ∈ es, ModelWriter e ∧ endSize e.before.external = want ∧ endSize e.before.external ≠ endSize e.after.external := by
    induction walk with
    | nil => exact (changed old).elim
    | @cons k d u events rest v accepted allowed tail induction =>
      let e : Edge := ⟨k,d,u,events⟩
      by_cases ok : endSize u.external = want
      · obtain ⟨v,member,hit⟩ := induction ok changed (fun edge h => bounded edge (List.mem_cons_of_mem _ h))
        exact ⟨v,List.mem_cons_of_mem _ member,hit⟩
      · have differs : endSize e.before.external ≠ endSize e.after.external := fun eq => ok (eq ▸ old)
        rcases (bounded e List.mem_cons_self).1 with fixed | writer
        · exact (differs (congrArg (fun r : Option FileContents => r.bind fun | .known n _ => some n | .unknown _ => none) fixed.1)).elim
        · exact ⟨e,List.mem_cons_self,writer,old,differs⟩
  exact first path (congrArg Prod.snd (file7_end_at_joint_launch launch started)) same frames

end ProvableZdr.Gate.Proof.Sub.KfFields
