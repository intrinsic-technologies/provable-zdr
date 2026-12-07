import ProvableZdr.Gate.Contracts.Boot.OpenPrepare
import ProvableZdr.Gate.Contracts.Boot.NsmPath
import ProvableZdr.Gate.Contracts.Boot.FileShape
import ProvableZdr.Gate.Proof.Files.Lookup
import ProvableZdr.Gate.Proof.Files.CreateDispatch

/-! The two writable PID 1 open paths resolve away from the boot marker. This is
the writable-path portion of the slot proof in `Machine.Pid1Cases`, below the
machine step so that the I/O reply proof can import it. -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources.Marker
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Files

private abbrev devName : List UInt8 := [100,101,118]
private abbrev nsmName : List UInt8 := [110,115,109]
private abbrev rootMd := {metadata .directory 0o755 with linkCount := 3}

/-- File and directory entries preserved from boot by the archived file contracts. -/
structure OpenTree (fs : FileSystem) (minor : Nat) : Prop where
  shape : ModelFileShape fs
  rootMeta : fs.metadata.get? 0 = some rootMd
  devMeta : fs.metadata.get? 1 = some (metadata .directory 0o755)
  nsmMeta : fs.metadata.get? 2 = some (Boot.nsmMetadata minor)
  rootNames : ∀ d, fs.directories.get? 0 = some d →
    d.entries.get? devName = some (.known 1)
  devDir : ∃ d, fs.directories.get? 1 = some d ∧ d.entries.get? nsmName = some (.known 2)

theorem openTree_history {h s} (reach : Reached installed h s)
    (files : ∀ e ∈ h, OnlyModelFile e) :
    ∃ minor, OpenTree s.external.fileSystem minor := by
  induction reach with
  | @boot b s ok loaded =>
    have tree := (Files.boot_files loaded).1
    refine ⟨b.minor, Boot.loaded_file_shape loaded, ?_, ?_, ?_, ?_, ?_⟩
    all_goals rw [tree]
    · rfl
    · rfl
    · rfl
    · intro d got
      let root := ((bootRoot gateElf 0).tree.directories.get? 0).getD {parent := 0, entries := {}}
      obtain rfl : d = root := Option.some.inj (got.symm.trans (by rfl))
      apply (privconst% ProvableZdr.Gate.Contracts.Boot.NsmPath ProvableZdr.Gate.Proof.Boot.known)
      decide +kernel
    · let dev := ((bootRoot gateElf 0).tree.directories.get? 1).getD {parent := 0, entries := {}}
      refine ⟨dev,rfl,?_⟩
      apply (privconst% ProvableZdr.Gate.Contracts.Boot.NsmPath ProvableZdr.Gate.Proof.Boot.known)
      decide +kernel
  | @snoc pre before d after es prior step ih =>
    obtain ⟨minor, old⟩ := ih (fun e mem => files e (List.mem_append_left _ mem))
    have last := files ⟨before,d,after,es⟩ (by simp)
    have shape := shape_after last
    obtain ⟨_,_,_,_,_,metas,_,dirs,names,_⟩ := last
    refine ⟨minor, shape, (metas 0 (by decide)).symm.trans old.rootMeta,
      (metas 1 (by decide)).symm.trans old.devMeta,
      (metas 2 (by decide)).symm.trans old.nsmMeta, ?_, ?_⟩
    · intro dir atDir
      obtain ⟨prev, atPrev, _, _, keep, _⟩ := names dir atDir
      exact (keep _ (by decide +kernel)).symm.trans (old.rootNames prev atPrev)
    · obtain ⟨dev, got, nsm⟩ := old.devDir
      exact ⟨dev, (dirs 1 (by decide)).symm.trans got, nsm⟩

inductive OpenPath where
  | nsm | model

def OpenPath.bytes : OpenPath → List UInt8
  | .nsm => [47,100,101,118,47,110,115,109]
  | .model => [47,109]

private def OpenPath.resolved : ResolveResult → Prop
  | .found file _ => file ≠ 6
  | _ => True

local macro "searchOpenDir" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `LinuxUser.FileSystem.Resolve `LinuxUser.FileSystem.searchableDirectory))
local macro "walkOpenDir" : tactic => do
  let walk := Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.FileSystem.Resolve `LinuxUser.FileSystem.walk)
  return ← `(tactic| unfold $walk)

private theorem paths_resolve {fs minor} (tree : OpenTree fs minor) (p : OpenPath)
    (start : Nat) (c : Credentials) (policy : FinalComponentPolicy) :
    OpenPath.resolved (fs.resolveFrom start c p.bytes policy) := by
  obtain ⟨root, rootAt⟩ := Option.isSome_iff_exists.mp tree.shape.directory
  have dev := tree.rootNames root rootAt
  obtain ⟨dir, dirAt, nsm⟩ := tree.devDir
  have search := (privconst% ProvableZdr.Gate.Proof.Files.Lookup ProvableZdr.Gate.Proof.Files.root_search_any)
    fs root c rootAt tree.rootMeta
  have devSearch : searchOpenDir fs c 1 = .ok (dir, metadata .directory 0o755) := by
    have perm : checkSearchPermission (metadata .directory 0o755) c = .permitted := by
      by_cases own : c.fsuid = 0 <;> by_cases grp : c.fsgid = 0 ∨ 0 ∈ c.supplementaryGroups <;>
        simp [checkSearchPermission, checkPermission, permittedByMode, FileMetadata.permissionBits,
          metadata, Llama2c.tmpfsMeta, own, grp, AccessRequest.bits]
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.FileSystem.Resolve `LinuxUser.FileSystem.searchableDirectory))))
    rw [dirAt, tree.devMeta]
    simp only [show (metadata .directory 0o755).kind = .directory from rfl,
      show (metadata .directory 0o755).fileSystemType = some .tmpfs from rfl,
      show (metadata .directory 0o755).encrypted = some false from rfl,
      show FileSystemType.tmpfs.properties.resolvesNames = true from rfl,
      Bool.not_true, Bool.false_eq_true, ite_false, perm]
  let names : OpenPath → List (List UInt8)
    | .nsm => [devName,nsmName] | .model => [Llama2c.ckptName]
  have parsed : Path.parse p.bytes = ⟨true, names p, false⟩ := by
    cases p <;> apply congrArg (fun parts => Path.mk true parts false) <;> decide +kernel
  have ne : p.bytes.isEmpty = false := by cases p <;> decide +kernel
  have nz : p.bytes.contains 0 = false := by cases p <;> decide +kernel
  have bound : ¬ p.bytes.length + 1 > pathMax := by cases p <;> decide +kernel
  simp only [FileSystem.resolveFrom, ne, nz, bound, parsed,
    Bool.false_eq_true, ↓reduceIte, tree.shape.root]
  cases p <;> dsimp only [names] <;> walkOpenDir <;> rw [search]
  all_goals simp (config := {decide := true}) only [devName, nsmName,
    show Llama2c.ckptName ≠ Path.dot by decide +kernel,
    show Llama2c.ckptName ≠ Path.dotDot by decide +kernel,
    show ¬ Llama2c.ckptName.length > nameMax by decide +kernel,
    ↓reduceIte, List.isEmpty_nil, List.isEmpty_cons, Bool.false_and, Bool.and_false, Bool.not_false,
    Bool.true_or, Bool.and_true, Bool.true_and]
  case nsm =>
    simp only [dev, tree.devMeta]
    change OpenPath.resolved ((privconst% LinuxUser.FileSystem.Resolve LinuxUser.FileSystem.walk)
      fs c policy maxSymlinks 1 [nsmName] false)
    walkOpenDir
    rw [devSearch]
    simp (config := {decide := true}) only [↓reduceIte, List.isEmpty_nil, Bool.and_false,
      Bool.false_and, Bool.false_eq_true, nsm, tree.nsmMeta]
    simp only [show (Boot.nsmMetadata minor).kind = .device (.known .character ⟨10, minor⟩) from rfl]
    repeat' first | exact (by decide : 2 ≠ 6) | trivial | split
  case model =>
    cases entry : root.entries.get? Llama2c.ckptName with
    | none =>
      cases root.complete <;> trivial
    | some e =>
      obtain rfl := tree.shape.name _ rootAt _ entry
      cases at7 : fs.metadata.get? 7 with
      | none => simp only [at7]; trivial
      | some md =>
        have reg := (tree.shape.model md at7).1
        simp only [at7, reg]
        repeat' first | exact (by decide : 7 ≠ 6) | trivial | split

/-- An existing file opened through either writable path has a different inode from the marker. -/
theorem lookup_away {k : KernelData} {minor} (tree : OpenTree k.fileSystem minor)
    (p : OpenPath) (rs : Open.Resources) (req : Open.Request) {file md}
    (hit : Open.lookup k rs req p.bytes = .existing file md) : file ≠ 6 := by
  unfold Open.lookup at hit
  split at hit <;> try contradiction
  rename_i start _
  split at hit <;> try contradiction
  have resolved := paths_resolve tree p start rs.credentials req.finalComponentPolicy
  split at hit <;> try contradiction
  all_goals
    rename_i walk
    rw [walk] at resolved
    repeat' first | contradiction | (cases hit; exact resolved) | split at hit

end ProvableZdr.Gate.Proof.Sub.Pid1FdSources.Marker
