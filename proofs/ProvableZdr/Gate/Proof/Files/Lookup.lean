import ProvableZdr.Gate.Proof.Files.History
import ProvableZdr.Gate.Proof.Files.Open

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files

private abbrev rootMetadata : FileMetadata := {metadata .directory 0o755 with linkCount := 3}

local macro "searchDir" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `LinuxUser.FileSystem.Resolve `LinuxUser.FileSystem.searchableDirectory))
local macro "walkDirs" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `LinuxUser.FileSystem.Resolve `LinuxUser.FileSystem.walk))

private theorem root_search_any (fs : FileSystem) (dir : Directory) (c : Credentials)
    (d : fs.directories.get? 0 = some dir) (m : fs.metadata.get? 0 = some rootMetadata) : searchDir fs c 0 = .ok (dir,rootMetadata) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.FileSystem.Resolve `LinuxUser.FileSystem.searchableDirectory))))
  rw [d,m]
  have permission : checkSearchPermission rootMetadata c = .permitted := by
    by_cases owner : c.fsuid = 0
    · simp [checkSearchPermission,checkPermission,permittedByMode,FileMetadata.permissionBits,
        metadata,Llama2c.tmpfsMeta,owner,AccessRequest.bits]
    · by_cases group : c.fsgid = 0 ∨ 0 ∈ c.supplementaryGroups <;>
        simp [checkSearchPermission,checkPermission,permittedByMode,FileMetadata.permissionBits,
          metadata,Llama2c.tmpfsMeta,owner,group,AccessRequest.bits]
  simp only [show (metadata .directory 0o755).kind = .directory from rfl,
    show (metadata .directory 0o755).fileSystemType = some .tmpfs from rfl,
    show (metadata .directory 0o755).encrypted = some false from rfl,
    show FileSystemType.tmpfs.properties.resolvesNames = true by decide +kernel,
    Bool.not_true,Bool.false_eq_true,ite_false,permission]

set_option linter.unusedVariables false in
/-- The root-owner form used by the boot reference proofs. -/
private theorem root_search (fs : FileSystem) (dir : Directory) (c : Credentials)
    (d : fs.directories.get? 0 = some dir) (m : fs.metadata.get? 0 = some rootMetadata)
    (uid : c.fsuid = 0) : searchDir fs c 0 = .ok (dir,rootMetadata) := root_search_any fs dir c d m

private theorem root_walk {fs : FileSystem} (c : Credentials) (shape : ModelFileShape fs)
    (md0 : fs.metadata.get? 0 = some rootMetadata)
    (start parent : FileId) (name : List UInt8)
    (absent : fs.resolveFrom start c [47,109] .createExclusive = .absent parent name) :
    parent = 0 ∧ name = Llama2c.ckptName ∧ fs.metadata.get? 7 = none := by
  obtain ⟨dir,hd⟩ := Option.isSome_iff_exists.mp shape.directory
  have search := root_search_any fs dir c hd md0
  unfold FileSystem.resolveFrom at absent
  have parsed : Path.parse [47,109] = ⟨true,[Llama2c.ckptName],false⟩ := by
    apply congrArg (fun comps => Path.mk true comps false)
    decide +kernel
  simp (config := {decide := true}) only [parsed, shape.root,
    ite_false, ite_true] at absent
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.FileSystem.Resolve `LinuxUser.FileSystem.walk)) at *))
  simp only [search,show Llama2c.ckptName ≠ Path.dot by decide +kernel,
    show Llama2c.ckptName ≠ Path.dotDot by decide +kernel,
    show ¬ Llama2c.ckptName.length > nameMax by decide +kernel,ite_false,List.isEmpty_nil,
    Bool.and_false,Bool.false_and,Bool.not_false,Bool.true_or,Bool.and_true,ite_true,Id.run] at absent
  cases entry : dir.entries.get? Llama2c.ckptName with
  | none =>
    rw [entry] at absent
    cases complete : dir.complete <;> simp [complete,pure,Pure.pure,bind,Bind.bind] at absent
    obtain ⟨rfl,rfl⟩ := absent
    refine ⟨rfl,rfl,?_⟩
    cases at7 : fs.metadata.get? 7 with
    | none => rfl
    | some md =>
      obtain ⟨_,_,_,_,d,found,linked⟩ := shape.model _ at7
      cases Option.some.inj (found.symm.trans hd)
      rw [entry] at linked
      contradiction
  | some value =>
    obtain rfl := shape.name dir hd value entry
    rw [entry] at absent
    cases at7 : fs.metadata.get? 7 with
    | none => simp [at7,-Std.TreeMap.get?_eq_getElem?] at absent
    | some md =>
      have regular := (shape.model _ at7).1
      simp [at7,regular,FinalComponentPolicy.checksProtectedRegular,-Std.TreeMap.get?_eq_getElem?] at absent
      split at absent <;> contradiction

/-- A successful negative lookup under the measured name identifies the root parent,
its boot metadata, and the absence of model metadata before this create. -/
theorem create_lookup_any_credentials {k : KernelData} {rs : Open.Resources} (shape : ModelFileShape k.fileSystem)
    (md0 : k.fileSystem.metadata.get? 0 = some rootMetadata)
    {parent name md} (found : Open.lookup k rs createRequest [47,109] = .creatable parent name md) :
    parent = 0 ∧ name = Llama2c.ckptName ∧ md = rootMetadata ∧ k.fileSystem.metadata.get? 7 = none := by
  have start : PathInit.lookupStart k rs.fileTable rs.fsContext createRequest.dirfd [47,109] =
      .directory rs.fsContext.currentDirectory := by rfl
  unfold Open.lookup at found
  simp only [start, show createRequest.pathOnly = false from rfl,
    show createRequest.creates = true from rfl, show createRequest.exclusive = true from rfl,
    Bool.false_eq_true, Bool.true_and, ite_false, ite_true] at found
  split at found <;> try contradiction
  split at found <;> try contradiction
  rename_i p n resolved
  have target := root_walk rs.credentials shape md0 _ p n resolved
  obtain ⟨rfl,rfl,missing⟩ := target
  rw [md0] at found
  dsimp only at found
  repeat first | contradiction | (cases found; exact ⟨rfl,rfl,rfl,missing⟩) | split at found
  all_goals simp_all

set_option linter.unusedVariables false in
theorem create_lookup {k : KernelData} {rs : Open.Resources} (shape : ModelFileShape k.fileSystem)
    (md0 : k.fileSystem.metadata.get? 0 = some rootMetadata) (uid : rs.credentials.fsuid = 0)
    {parent name md} (found : Open.lookup k rs createRequest [47,109] = .creatable parent name md) :
    parent = 0 ∧ name = Llama2c.ckptName ∧ md = rootMetadata ∧ k.fileSystem.metadata.get? 7 = none :=
  create_lookup_any_credentials shape md0 found

end ProvableZdr.Gate.Proof.Files
