import ProvableZdr.Gate.Proof.Machine.KernelFrame.Run
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.OpenTree
import ProvableZdr.Gate.Proof.Files.MetadataEdge
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.ExecFiles

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserPrelude LinuxUserProofs

private theorem cursorAlong {a tail z} (walk : CallSetup.DispatcherPath a tail z)
    (edges : ∀ e ∈ tail, OnlyModelFile e) :
    a.external.fileSystem.nextFile ≤ z.external.fileSystem.nextFile := by
  induction walk with
  | nil => exact Nat.le_refl _
  | @cons start decision after es more final step _ rest ih =>
    let e : Edge := ⟨start,decision,after,es⟩
    have next := (edges e (by simp [e])).2.2.1
    have grows : start.external.fileSystem.nextFile ≤ after.external.fileSystem.nextFile := by
      rcases next with eq | ⟨lo,hi,_⟩
      · exact Nat.le_of_eq eq.symm
      · change start.external.fileSystem.nextFile = 7 at lo
        change after.external.fileSystem.nextFile = 8 at hi
        exact lo ▸ hi ▸ (by decide : 7 ≤ 8)
    exact Nat.le_trans grows (ih (fun x mem => edges x (List.mem_cons_of_mem _ mem)))

/-- A successful exec has an inode-7 row. The inode allocator never goes backwards,
and the machine invariant makes a missing model row imply that its cursor is still 7. -/
theorem recordedModelMetadata {run loaded j s} (record : RecordedReplySource run loaded j s) :
    (j.external.fileSystem.metadata.get? 7).isSome = true := by
  obtain ⟨h,w,i,q,joint,b,req,weights,_,inv,src,rec,_,launch,_⟩ := record
  have seed := launch.2.2
  rw [rec.started] at seed
  obtain ⟨projected,project,_,files,_⟩ := seed
  obtain ⟨md,_,row,_⟩ := files.regular 7 _ (.inl ⟨rfl,rfl⟩)
  have same : projected.external.fileSystem = joint.external.fileSystem := by
    unfold projectStart at project
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at project
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,rfl⟩ := project
    rfl
  obtain ⟨x,mem,_,atStart⟩ := recordedExecMember rec.projection rec.started
  have member : x ∈ h := List.mem_of_mem_take (List.mem_of_mem_drop mem)
  obtain ⟨pre,tail,splitAt⟩ := List.mem_iff_append.mp member
  have walk := (CallSetup.last_segment (e := x) (splitAt ▸ inv.reached)).2
  rw [same,← atStart] at row
  cases tail with
  | nil => cases walk; exact Option.isSome_of_eq_some row
  | cons e tail =>
    have before : x.after = e.before := by cases walk; rfl
    have cut : h = (pre ++ [x]) ++ e :: tail := by simpa only [List.append_assoc,List.cons_append,List.nil_append] using splitAt
    have start := (sourceAtTake src cut).extra.modelCursor.refs.tree
    rw [← before] at start
    have bounded := start.metaKeys 7 (Std.TreeMap.mem_keys.mpr (Std.TreeMap.mem_iff_isSome_getElem?.mpr
      (Option.isSome_of_eq_some row)))
    have grows := cursorAlong walk (fun y inside => (inv.edges y (splitAt ▸ List.mem_append_right pre
      (List.mem_cons_of_mem x inside))).files)
    cases miss : j.external.fileSystem.metadata.get? 7 with
    | some => rfl
    | none =>
      rw [src.extra.modelCursor.absent miss] at grows
      exact ((Nat.lt_irrefl 7) (Nat.lt_of_lt_of_le bounded grows)).elim

/-- The actual joint tree and host identity mapping at a recorded source. -/
theorem recordedOpenTree {run loaded j s} (record : RecordedReplySource run loaded j s) (n : EngineOpenName) :
    Nonempty (OpenTreeAt j.external.fileSystem n) ∧ j.external.hostFacts.fileIdentitiesMapped = .known true := by
  have present := recordedModelMetadata record
  obtain ⟨_,_,_,_,_,_,_,_,_,inv,src,_⟩ := record
  have past := fun e mem => (inv.edges e mem).files
  have shape := Quiet.shape_of_invariant inv
  obtain ⟨dir,atDir⟩ := Option.isSome_iff_exists.mp shape.directory
  have rootMd := Files.root_metadata_history inv.reached past
  obtain ⟨_,limits⟩ := src.machine.file7.limits
  refine ⟨?_,congrArg Prod.fst limits⟩
  cases n with
  | tokenizer =>
    have entry := (Files.exec_directory inv.reached past dir atDir).2
    have token := (Files.exec_tokenizer inv.reached past).1
    exact ⟨⟨0,dir,_,_,shape.root,atDir,rootMd,rfl,rfl,rfl,rfl,rfl,entry,token,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩
  | model =>
    obtain ⟨md,found⟩ := Option.isSome_iff_exists.mp present
    obtain ⟨reg,mode,_,_,d,atD,entry⟩ := shape.model md found
    cases Option.some.inj (atDir.symm.trans atD)
    obtain ⟨⟨features,mount⟩,_⟩ := Files.model_features_history inv.reached (Files.metadata_edge_of_invariant inv).1 md found
    exact ⟨⟨0,_,_,md,shape.root,atDir,rootMd,rfl,rfl,rfl,rfl,rfl,entry,found,reg,
      (src.machine.file7.metadata md found).tmpfs,mode,features.1,features.2.1,features.2.2.1,features.2.2.2,mount⟩⟩

theorem siteOpenHost {run loaded j s} (origin : ReplySiteOrigin run loaded j s) :
    j.external.hostFacts.fileIdentitiesMapped = .known true := by
  cases origin with
  | source rec => exact (recordedOpenTree rec .model).2
  | afterNetwork rec step =>
    exact (congrArg (fun v : EngineProjection.EngineSocketView => v.machine.external.hostFacts.fileIdentitiesMapped)
      (EngineProjection.network_view step)).trans (recordedOpenTree rec .model).2
  | afterRun rec step _ =>
    have mapped := (recordedOpenTree rec .model).2
    obtain ⟨_,_,_,_,_,_,_,_,_,_,src,_⟩ := rec
    exact (congrArg Prod.fst (KernelFrame.run_edits src.machine step).limits.1).trans mapped

/-- Instruction and network edges preserve the tree at the source of an H0 call. -/
theorem siteOpenTrees {b req weights run loaded j s jt st e past}
    (launch : runqLaunch gateElf b req weights run loaded) (safe : Llama2c.PrefixConfined engineElf)
    (site : ChildSyscallSiteSrc run loaded j s jt st e)
    (hist : AdmittedEdges loaded past s) (live : ∀ x ∈ past, Ladder.exitStatus? x.events = none) (n : EngineOpenName) :
    Nonempty (OpenTreeAt j.external.fileSystem n) ∧ Nonempty (OpenTreeAt s.external.fileSystem n) := by
  refine ⟨?_,soloOpenTree launch safe hist live n⟩
  cases site.origin with
  | source rec => exact (recordedOpenTree rec n).1
  | afterNetwork rec step => rw [(Quiet.network_frame step).1.files.tree]; exact (recordedOpenTree rec n).1
  | afterRun rec step _ =>
    have tree := (recordedOpenTree rec n).1
    obtain ⟨_,_,_,_,_,_,_,_,_,inv,src,_⟩ := rec
    rw [(Quiet.runFiles Quiet.Handlers.memoryInodes Quiet.cpuInodes step
      (Quiet.sealed_source_final Sub.CatalogFrames.catalogHandlerFrames Quiet.Handlers.sealedFileRows inv src)
      src.machine.pid1.noKvm).1.tree]
    exact tree

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
