import ProvableZdr.Gate.Proof.EngineProjection.ReadFileSource
import ProvableZdr.Gate.Proof.Files.MetadataEdge
import LinuxUserProofs.Musl.Open.Proof

namespace ProvableZdr.Gate.Proof.EngineProjectionCases.EngineOpen
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.EngineProjection
open LinuxUser.Syscalls LinuxUser.Syscalls.Files Extra.ChildTrack

private theorem resolved {fs : FileSystem} {cwd cred path name file md}
    (root : fs.root? = some 0) (dir : Directory) (atRoot : fs.directories.get? 0 = some dir)
    (rootMd : fs.metadata.get? 0 = some {metadata .directory 0o755 with linkCount := 3})
    (nonempty : path.isEmpty = false) (noNul : path.contains (0 : UInt8) = false)
    (short : ¬path.length + 1 > pathMax) (parsed : Path.parse path = ⟨true,[name],false⟩)
    (plain : name ≠ Path.dot ∧ name ≠ Path.dotDot ∧ ¬name.length > nameMax)
    (entry : dir.entries.get? name = some (.known file)) (found : fs.metadata.get? file = some md)
    (regular : md.kind = .regular) (mount : md.mountPoint = false) :
    fs.resolveFrom cwd cred path .follow = .found file md := by
  have search := (privconst% ProvableZdr.Gate.Proof.Files.Lookup
    ProvableZdr.Gate.Proof.Files.root_search_any) fs dir cred atRoot rootMd
  simp only [FileSystem.resolveFrom,nonempty,noNul,short,parsed,root,
    Bool.false_eq_true,↓reduceIte]
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.FileSystem.Resolve `LinuxUser.FileSystem.walk))))
  simp only [search,plain.1,plain.2.1,plain.2.2,entry,found,mount,regular,↓reduceIte,List.isEmpty_nil,
    Bool.true_and,Bool.false_and,Bool.false_eq_true,bind,pure]
  rfl

private theorem permission {md : FileMetadata} (features : Files.launchFeatures md) (cred req) :
    checkPermission md cred req ≠ .unmodeledAcl := by
  simp only [checkPermission,features.2.2.2,Bool.false_and,Bool.false_eq_true,ite_false]
  split <;> nofun

private theorem implementation {md : FileMetadata} (features : Files.launchFeatures md)
    (fs : md.fileSystemType = some .tmpfs) (regular : md.kind = .regular) :
    checkedOpenImplementation md = .ok .shmem := by
  unfold checkedOpenImplementation
  rw [fs,regular]
  change (match (privconst% LinuxUser.Syscalls.Files.Descriptor LinuxUser.Syscalls.Files.featureFactsGap?)
    "open" md with | some reason => Except.error reason | none => .ok FileSystemImplementation.shmem) = _
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Files.Descriptor `LinuxUser.Syscalls.Files.featureFactsGap?))))
  rw [features.1,features.2.1,features.2.2.1]
  rfl

private theorem knownLookup {k : KernelData} {rs : Open.Resources} {addr mode file md path}
    (start : PathInit.lookupStart k rs.fileTable rs.fsContext (readRequest addr mode).dirfd path =
      .directory rs.fsContext.currentDirectory)
    (identity : k.hostFacts.fileIdentitiesMapped = .known true)
    (hit : k.fileSystem.resolveFrom rs.fsContext.currentDirectory rs.credentials path .follow = .found file md)
    (regular : md.kind = .regular) (fs : md.fileSystemType = some .tmpfs) (features : Files.launchFeatures md)
    (reason : String) : Open.lookup k rs (readRequest addr mode) path ≠ .gap reason := by
  have permits := permission features rs.credentials (readRequest addr mode).accessRequest
  have impl := implementation features fs regular
  have policy : (readRequest addr mode).finalComponentPolicy = .follow := by
    change (readRequest 0 0).finalComponentPolicy = .follow
    decide +kernel
  unfold Open.lookup
  rw [start,identity,policy]
  rw [show (Recorded.known true).requireHoldsExcept (.fileIdentities "open") = .ok () by rfl]
  simp only [hit,impl]
  intro bad
  repeat' (split at bad <;> try contradiction)
  all_goals first | contradiction | exact permits (by assumption) | (rename_i eq; rw [impl] at eq; cases eq)

/-- Once the current child has a recorded checkpoint, both permitted names resolve
to ordinary tmpfs files through the immutable root directory. -/
theorem choiceNoGap {h s w k addr mode n} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (tree : k.fileSystem = s.external.fileSystem) (host : k.hostFacts = s.external.hostFacts)
    (eof : fileEndFacts s.external 7 = (false,some n)) (r : Open.Resources)
    (space : k.currentSpace? = some r.space) (path : Llama2c.OpenPathOk {s with external := k} addr) :
    Musl.OpenNoGap k r (readRequest addr mode) := by
  have past := fun e m => (inv.edges e m).files
  have shape := Quiet.shape_of_invariant inv
  obtain ⟨dir,atRoot⟩ := Option.isSome_iff_exists.mp shape.directory
  have rootMd := Files.root_metadata_history inv.reached past
  obtain ⟨lim,writer⟩ := src.machine.file7.limits
  have identity : k.hostFacts.fileIdentitiesMapped = .known true := host ▸ congrArg Prod.fst writer
  -- the proofs package: `OpenNoGap` ends with the truncation and the interpreter parts;
  -- the read request neither truncates nor modifies.
  refine ⟨?_,?_,?_,VM.OpenTruncateTargets.of_no_truncate ?_,VM.OpenInterpreterNoGap.of_readOnly ?_⟩
  · intro why bad
    unfold Open.prepare at bad
    have flags : (readRequest addr mode).hasUnmodeledFlags = false := by
      change (readRequest 0 0).hasUnmodeledFlags = false; decide +kernel
    rw [flags] at bad
    repeat' (split at bad <;> try contradiction)
  · intro p prepared reason
    rcases prepared_path path space prepared with rfl | rfl
    · obtain ⟨md,found⟩ : ∃ md, s.external.fileSystem.metadata.get? 7 = some md := by
        apply Option.isSome_iff_exists.mp
        cases miss : s.external.fileSystem.metadata.get? 7 with
        | some => rfl
        | none =>
          have endAt := congrArg Prod.snd eof
          cases contents : s.external.fileSystem.contents.get? 7 with
          | none => simp only [fileEndFacts,contents,Option.bind_none,reduceCtorEq] at endAt
          | some data =>
            have bound := src.extra.modelCursor.refs.tree.contents 7
              (Std.TreeMap.mem_keys.mpr (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some contents)))
            rw [src.extra.modelCursor.absent miss] at bound
            exact (Nat.lt_irrefl _ bound).elim
      obtain ⟨reg,_,_,_,dir',atRoot',entry⟩ := shape.model md found
      cases Option.some.inj (atRoot'.symm.trans atRoot)
      obtain ⟨⟨features,mount⟩,_⟩ := Files.model_features_history inv.reached
        (Files.metadata_edge_of_invariant inv).1 md found
      apply knownLookup (file := 7) (md := md) rfl identity _ reg (src.machine.file7.metadata md found).tmpfs features reason
      rw [tree]
      exact resolved shape.root _ atRoot rootMd rfl rfl (by decide)
        (show Path.parse [47,109] = ⟨true,[Llama2c.ckptName],false⟩ by rfl') (by decide +kernel)
        entry found reg mount
    · have tok := (Files.exec_directory inv.reached past dir atRoot).2
      have found := (Files.exec_tokenizer inv.reached past).1
      apply knownLookup (file := 5) (md := metadata .regular 0o444) rfl identity _ rfl rfl
        ⟨rfl,rfl,rfl,rfl⟩ reason
      rw [tree]
      exact resolved shape.root _ atRoot rootMd rfl rfl (by decide)
        (show Path.parse [47,116] = ⟨true,[Llama2c.tokName],false⟩ by rfl') (by decide +kernel)
        tok found rfl rfl
  · intro p prepared file md found why
    have regular := (engine_open_lookup inv tree (prepared_path path space prepared) found).2
    unfold Open.openTarget
    simp [regular]
  · intro device
    change (readRequest 0 0).truncates device = false
    cases device <;> decide +kernel
  · change (readRequest 0 0).modifies = false
    decide +kernel

end ProvableZdr.Gate.Proof.EngineProjectionCases.EngineOpen
