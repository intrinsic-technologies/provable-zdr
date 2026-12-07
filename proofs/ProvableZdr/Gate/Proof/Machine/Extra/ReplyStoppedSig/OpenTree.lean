import ProvableZdr.Gate.Contracts.Boot.OpenLookup
import ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedSig.OpenPrepare
import ProvableZdr.Gate.Proof.Files.MetadataEdge
import ProvableZdr.Gate.Contracts.Launch.ExecTree
import ProvableZdr.Gate.Proof.Sub.KfFields.LaunchSettings

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases.OpenPaths
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Syscalls Syscalls.Files

private abbrev markerName : List UInt8 := [46,122,100,114,45,101,105,102]
private abbrev devName : List UInt8 := [100,101,118]
private abbrev nsmName : List UInt8 := [110,115,109]
private abbrev rootMd := {metadata .directory 0o755 with linkCount := 3}

/-- File and directory entries preserved from boot by the archived file contracts. -/
structure OpenTree (fs : FileSystem) (minor : Nat) : Prop where
  shape : ModelFileShape fs
  rootMeta : fs.metadata.get? 0 = some rootMd
  markerMeta : fs.metadata.get? 6 = some (metadata .regular 0o444)
  devMeta : fs.metadata.get? 1 = some (metadata .directory 0o755)
  nsmMeta : fs.metadata.get? 2 = some (Boot.nsmMetadata minor)
  rootNames : ∀ d, fs.directories.get? 0 = some d →
    d.entries.get? markerName = some (.known 6) ∧ d.entries.get? devName = some (.known 1)
  devDir : ∃ d, fs.directories.get? 1 = some d ∧ d.entries.get? nsmName = some (.known 2)

def TreeAt (k : KernelData) (minor : Nat) : Prop :=
  OpenTree k.fileSystem minor ∧ k.hostFacts.nsmMinor = some minor ∧ Driver.validDynamicMinor minor

private theorem treeHistory {h s} (reach : Reached installed h s)
    (files : ∀ e ∈ h, OnlyModelFile e)
    (stable : ∀ e ∈ h, e.after.external.hostFacts = e.before.external.hostFacts) :
    ∃ minor, TreeAt s.external minor := by
  induction reach with
  | @boot b s ok loaded =>
    have tree := (Files.boot_files loaded).1
    refine ⟨b.minor, ⟨Boot.loaded_file_shape loaded, ?_, ?_, ?_, ?_, ?_, ?_⟩,(Boot.loaded_open_environment loaded).1,ok.2.1⟩
    all_goals rw [tree]
    · rfl
    · rfl
    · rfl
    · rfl
    · intro d got
      let root := ((bootRoot gateElf 0).tree.directories.get? 0).getD {parent := 0, entries := {}}
      obtain rfl : d = root := Option.some.inj (got.symm.trans (by rfl))
      constructor <;> apply (privconst% ProvableZdr.Gate.Contracts.Boot.NsmPath ProvableZdr.Gate.Proof.Boot.known) <;>
        decide +kernel
    · let dev := ((bootRoot gateElf 0).tree.directories.get? 1).getD {parent := 0, entries := {}}
      refine ⟨dev,rfl,?_⟩
      apply (privconst% ProvableZdr.Gate.Contracts.Boot.NsmPath ProvableZdr.Gate.Proof.Boot.known)
      decide +kernel
  | @snoc pre before d after es prior step ih =>
    obtain ⟨minor, old, host, valid⟩ := ih (fun e mem => files e (List.mem_append_left _ mem)) (fun e mem => stable e (List.mem_append_left _ mem))
    have last := files ⟨before,d,after,es⟩ (by simp)
    have shape := shape_after last
    obtain ⟨_,_,_,_,_,metas,_,dirs,names,_⟩ := last
    refine ⟨minor, ⟨shape, (metas 0 (by decide)).symm.trans old.rootMeta,
      (metas 6 (by decide)).symm.trans old.markerMeta, (metas 1 (by decide)).symm.trans old.devMeta,
      (metas 2 (by decide)).symm.trans old.nsmMeta, ?_, ?_⟩, (congrArg (fun host => host.nsmMinor) (stable ⟨before,d,after,es⟩ (by simp))).trans host, valid⟩
    · intro dir atDir
      obtain ⟨prev, atPrev, _, _, keep, _⟩ := names dir atDir
      obtain ⟨marker, dev⟩ := old.rootNames prev atPrev
      exact ⟨(keep _ (by decide +kernel)).symm.trans marker, (keep _ (by decide +kernel)).symm.trans dev⟩
    · obtain ⟨dev, got, nsm⟩ := old.devDir
      exact ⟨dev, (dirs 1 (by decide)).symm.trans got, nsm⟩

theorem treeAt {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    ∃ minor, TreeAt s.external minor := by
  apply treeHistory inv.reached (fun e mem => (inv.edges e mem).files)
  intro e mem
  obtain ⟨n, atE⟩ := List.getElem?_of_mem mem
  obtain ⟨_, before⟩ := inv.prefix n e atE
  exact Sub.KfFields.HostSettings.step before (src.prefixMachine e mem) (reached_edge_step inv.reached mem)

inductive OpenPath where
  | marker | nsm | model

def OpenPath.bytes : OpenPath → List UInt8
  | .marker => 47 :: markerName
  | .nsm => [47,100,101,118,47,110,115,109]
  | .model => [47,109]

def resolved (p : OpenPath) (fs : FileSystem) (minor : Nat) : ResolveResult → Prop
  | .found file md => match p with
    | .marker => file = 6 ∧ md = metadata .regular 0o444
    | .nsm => file = 2 ∧ md = Boot.nsmMetadata minor
    | .model => file = 7 ∧ fs.metadata.get? 7 = some md
  | .absent parent name => p = .model ∧ parent = 0 ∧ name = Llama2c.ckptName
  | .error _ => True
  | .gap _ => False

local macro "searchOpenDir" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `LinuxUser.FileSystem.Resolve `LinuxUser.FileSystem.searchableDirectory))
local macro "walkOpenDir" : tactic => do
  let walk := Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.FileSystem.Resolve `LinuxUser.FileSystem.walk)
  return ← `(tactic| unfold $walk)

theorem paths_resolve {h s w minor} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (atTree : TreeAt s.external minor) (p : OpenPath)
    (start : Nat) (c : Credentials) (policy : FinalComponentPolicy) :
    resolved p s.external.fileSystem minor (s.external.fileSystem.resolveFrom start c p.bytes policy) := by
  let fs := s.external.fileSystem
  have tree : OpenTree fs minor := atTree.1
  obtain ⟨root, rootAt⟩ := Option.isSome_iff_exists.mp tree.shape.directory
  obtain ⟨marker, dev⟩ := tree.rootNames root rootAt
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
    | .marker => [markerName] | .nsm => [devName,nsmName] | .model => [Llama2c.ckptName]
  change resolved p fs minor (fs.resolveFrom start c p.bytes policy)
  have parsed : Path.parse p.bytes = ⟨true, names p, false⟩ := by
    cases p <;> apply congrArg (fun parts => Path.mk true parts false) <;> decide +kernel
  have ne : p.bytes.isEmpty = false := by cases p <;> decide +kernel
  have nz : p.bytes.contains 0 = false := by cases p <;> decide +kernel
  have bound : ¬ p.bytes.length + 1 > pathMax := by cases p <;> decide +kernel
  simp only [FileSystem.resolveFrom, ne, nz, bound, parsed,
    Bool.false_eq_true, ↓reduceIte, tree.shape.root]
  have notSticky : ((metadata .directory 0o755).mode &&& FileMode.S_ISVTX != 0) = false := by decide +kernel
  cases p <;> dsimp only [names] <;> walkOpenDir <;> rw [search]
  all_goals simp (config := {decide := true}) only [markerName, devName, nsmName,
    show Llama2c.ckptName ≠ Path.dot by decide +kernel,
    show Llama2c.ckptName ≠ Path.dotDot by decide +kernel,
    show ¬ Llama2c.ckptName.length > nameMax by decide +kernel,
    ↓reduceIte, List.isEmpty_nil, List.isEmpty_cons, Bool.false_and, Bool.and_false, Bool.not_false,
    Bool.true_or, Bool.and_true, Bool.true_and, pure, bind, Pure.pure, Bind.bind]
  case marker =>
    simp only [marker, tree.markerMeta]
    simp only [show (metadata .regular 0o444).kind = .regular from rfl]
    repeat' first | exact ⟨rfl,rfl⟩ | trivial | contradiction | split
    all_goals rename_i bad; simp only [Bool.and_eq_true] at bad; exact False.elim (Bool.noConfusion (notSticky.symm.trans bad.1.1.1.2))
  case nsm =>
    simp only [dev, tree.devMeta]
    change resolved OpenPath.nsm fs minor ((privconst% LinuxUser.FileSystem.Resolve LinuxUser.FileSystem.walk)
      fs c policy maxSymlinks 1 [nsmName] false)
    walkOpenDir
    rw [devSearch]
    simp (config := {decide := true}) only [↓reduceIte, List.isEmpty_nil, Bool.and_false,
      Bool.false_and, Bool.false_eq_true, pure, bind, Pure.pure, Bind.bind, nsm, tree.nsmMeta]
    simp only [show (Boot.nsmMetadata minor).kind = .device (.known .character ⟨10, minor⟩) from rfl]
    repeat' first | exact ⟨rfl,rfl⟩ | trivial | split
    all_goals rename_i bad; simp only [Bool.and_eq_true] at bad; exact False.elim (Bool.noConfusion (notSticky.symm.trans bad.1.1.1.2))
  case model =>
    cases entry : root.entries.get? Llama2c.ckptName with
    | none =>
      have absent : fs.metadata.get? 7 = none := by
        cases at7 : fs.metadata.get? 7 with
        | none => rfl
        | some m =>
          obtain ⟨_,_,_,_,d,got,link⟩ := tree.shape.model m at7
          cases Option.some.inj (got.symm.trans rootAt)
          rw [entry] at link
          contradiction
      have complete := (Files.exec_directory inv.reached (fun e mem => (inv.edges e mem).files) root rootAt).1
      rw [complete]
      exact ⟨rfl,rfl,rfl⟩
    | some e =>
      obtain rfl := tree.shape.name _ rootAt _ entry
      cases at7 : fs.metadata.get? 7 with
      | none =>
        have small := (src.extra.modelCursor.refs.tree.dirs (0,root)
          (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr rootAt)).2.2 (Llama2c.ckptName,.known 7)
          (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr entry) 7 rfl
        rw [src.extra.modelCursor.absent at7] at small
        exact (Nat.lt_irrefl _ small).elim
      | some md =>
        have reg := (tree.shape.model md at7).1
        have off := ((Files.model_features_history inv.reached (Files.metadata_edge_of_invariant inv).1) md at7).1.2
        simp only [at7, reg, off,Bool.false_and, Bool.false_eq_true,ite_false]
        repeat' first | exact ⟨rfl,at7⟩ | trivial | split
        all_goals rename_i bad; simp only [Bool.and_eq_true] at bad; exact False.elim (Bool.noConfusion (notSticky.symm.trans bad.1.1.1.2))

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases.OpenPaths
