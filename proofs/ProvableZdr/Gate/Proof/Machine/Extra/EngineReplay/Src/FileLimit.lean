import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ModelFileJoint

/-! # The size bound of the model and the tokenizer at a reached site

`lseek(fd, 0, SEEK_END)` compares the file size with the bound of the file's metadata
(`maxBytes`), so both machines must hold the same bound. `RegularFileHolds` does not record it.
`FileLimit` is that one field: the tmpfs bound `MAX_LFS_FILESIZE`.

- The joint machine at a recorded source: the model by the machine invariant (`File7.metadata`),
  the tokenizer by its boot row (`Files.exec_tokenizer`). A matched run and a network event keep
  the file tree, as in `jointModelFiles`.
- The standalone machine: its file tree is the launch's along the live prefix (`Safe.files`),
  and the launch states the bound (`Llama2c.Files.regular`). -/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Extra.ChildTrack Sub.ChildExec
open Sub.ChildExec.ImageParts Files LinuxUser.Syscalls LinuxUser.Syscalls.Files

/-- A metadata row of file `id` carries the tmpfs size bound. -/
def FileLimit (k : KernelData) (id : FileId) : Prop :=
  ∀ md, k.fileSystem.metadata.get? id = some md → md.maxBytes = .known (.exact Llama2c.maxLfsFileSize)

/-- The bound at a source of the joint history. -/
theorem sourceFileLimit {h j w} (inv : Invariant installed h j w) (src : SourceFacts h j) (file : FileId)
    (which : file = soloPorts.model ∨ file = soloPorts.tokenizer) : FileLimit j.external file := by
  rcases which with rfl | rfl
  · intro md row
    exact (src.machine.file7.metadata md row).maximum
  · intro md row
    obtain ⟨known,_⟩ := Files.exec_tokenizer inv.reached (fun e mem => (inv.edges e mem).files)
    cases Option.some.inj (known.symm.trans row)
    rfl

/-- The bound on the joint machine at every reached site. -/
theorem jointFileLimit {run loaded j s jt st e} (site : ChildSyscallSiteSrc run loaded j s jt st e)
    (file : FileId) (which : file = soloPorts.model ∨ file = soloPorts.tokenizer) :
    FileLimit j.external file := by
  cases site.origin with
  | source record =>
    obtain ⟨_,_,_,_,_,_,_,_,_,inv,src,_⟩ := record
    exact sourceFileLimit inv src file which
  | afterRun record step _ =>
    obtain ⟨_,_,_,_,_,_,_,_,_,inv,src,_⟩ := record
    have frame := (Quiet.runFiles Quiet.Handlers.memoryInodes Quiet.cpuInodes step
      (Quiet.sealed_source_final Sub.CatalogFrames.catalogHandlerFrames Quiet.Handlers.sealedFileRows inv src)
      src.machine.pid1.noKvm).1
    intro md row
    rw [frame.tree] at row
    exact sourceFileLimit inv src file which md row
  | afterNetwork record step =>
    obtain ⟨_,_,_,_,_,_,_,_,_,inv,src,_⟩ := record
    have frame := (Quiet.network_frame step).1.files
    intro md row
    rw [frame.tree] at row
    exact sourceFileLimit inv src file which md row

/-- The bound on the standalone machine along a live admitted prefix. -/
theorem soloFileLimit {b req weights run loaded past s}
    (launch : runqLaunch gateElf b req weights run loaded) (safe : Llama2c.PrefixConfined engineElf)
    (hist : AdmittedEdges loaded past s) (live : ∀ x ∈ past, Ladder.exitStatus? x.events = none)
    {id : FileId} (which : id = soloPorts.model ∨ id = soloPorts.tokenizer) : FileLimit s.external id := by
  have fs := (ProvableZdr.Gate.LinuxLemmas.prefix_state (safe _ _ _ _ _ _ _ _ launch.2.1) (past.map Edge.decision)).files
  have cut := (FrameProofs.extend_solo_prefix hist live []).1
  simp only [Ladder.trace,List.append_nil] at cut
  rw [cut] at fs
  intro md row
  rw [fs.1] at row
  rcases which with rfl | rfl
  · obtain ⟨md',_pages,known,_reg,_tmp,_mode,_owner,_group,_ro,_enc,_ver,_dax,_acl,_mount,bound,_⟩ :=
      launch.2.1.files.regular _ _ (.inl ⟨rfl,rfl⟩)
    cases Option.some.inj (known.symm.trans row)
    exact bound
  · obtain ⟨md',_pages,known,_reg,_tmp,_mode,_owner,_group,_ro,_enc,_ver,_dax,_acl,_mount,bound,_⟩ :=
      launch.2.1.files.regular _ _ (.inr ⟨rfl,rfl⟩)
    cases Option.some.inj (known.symm.trans row)
    exact bound

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
