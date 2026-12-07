import ProvableZdr.Gate.Contracts.Launch.ExecTree
import ProvableZdr.Gate.Proof.Files.Lookup
import ProvableZdr.Gate.Proof.Machine.Quiet.Frame

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Syscalls LinuxUser.Syscalls.Files

/-- The open flags of a pending engine call select read-only, noncreating lookup. -/
abbrev readRequest (path mode : BitVec 64) := Open.Request.build At.AT_FDCWD path Llama2c.openFlagsRO mode

private theorem existing_resolved {k : KernelData} {rs : Open.Resources} {addr mode path file md}
    (found : Open.lookup k rs (readRequest addr mode) path = .existing file md) :
    ∃ start, k.fileSystem.resolveFrom start rs.credentials path .follow = .found file md := by
  unfold Open.lookup at found
  split at found <;> try contradiction
  split at found <;> try contradiction
  have policy : (readRequest addr mode).finalComponentPolicy = .follow := by
    change (readRequest 0 0).finalComponentPolicy = .follow
    decide +kernel
  rw [policy] at found
  split at found <;> try contradiction
  all_goals
    repeat' first | contradiction | (split at found)
  all_goals cases found; exact ⟨_, by assumption⟩

private theorem resolve_root_file {fs : FileSystem} {cwd cred path name file md inode}
    (root : fs.root? = some 0) (dir : Directory) (atRoot : fs.directories.get? 0 = some dir)
    (rootMd : fs.metadata.get? 0 = some {metadata .directory 0o755 with linkCount := 3})
    (nonempty : path.isEmpty = false) (noNul : path.contains (0 : UInt8) = false)
    (short : ¬path.length + 1 > pathMax) (parsed : Path.parse path = ⟨true,[name],false⟩)
    (plain : name ≠ Path.dot ∧ name ≠ Path.dotDot ∧ ¬name.length > nameMax)
    (link : ∀ entry, dir.entries.get? name = some entry → entry = .known inode)
    (regular : ∀ m, fs.metadata.get? inode = some m → m.kind = .regular)
    (resolved : fs.resolveFrom cwd cred path .follow = .found file md) :
    file = inode ∧ md.kind = .regular := by
  have search := (privconst% ProvableZdr.Gate.Proof.Files.Lookup
    ProvableZdr.Gate.Proof.Files.root_search_any) fs dir cred atRoot rootMd
  simp only [FileSystem.resolveFrom,nonempty,noNul,short,parsed,root,
    Bool.false_eq_true,↓reduceIte,Id.run] at resolved
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.FileSystem.Resolve `LinuxUser.FileSystem.walk)) at *))
  simp only [search,plain.1,plain.2.1,plain.2.2,↓reduceIte,List.isEmpty_nil,
    Bool.true_and,Bool.false_and,Bool.false_eq_true] at resolved
  cases atName : dir.entries.get? name with
  | none =>
    cases complete : dir.complete <;> simp only [atName,complete,Bool.false_eq_true,↓reduceIte] at resolved <;> contradiction
  | some e =>
    obtain rfl := link e atName
    simp only [atName,bind,pure] at resolved
    cases atFile : fs.metadata.get? inode with
    | none => rw [atFile] at resolved; contradiction
    | some m =>
      have reg := regular m atFile
      simp only [atFile,reg] at resolved
      repeat' (split at resolved <;> try contradiction)
      cases resolved
      exact ⟨rfl,reg⟩

/-- A successful absolute lookup at any stage of the read-only engine open
resolves the checkpoint name to inode 7 or the tokenizer name to inode 5. -/
theorem engine_open_lookup {h s w} (inv : Invariant installed h s w) {k : KernelData}
    (tree : k.fileSystem = s.external.fileSystem) {rs addr mode path file md}
    (literal : path = [47,109] ∨ path = [47,116])
    (found : Open.lookup k rs (readRequest addr mode) path = .existing file md) :
    (file = 7 ∨ file = 5) ∧ md.kind = .regular := by
  obtain ⟨start, resolved⟩ := existing_resolved found
  rw [tree] at resolved
  have past := fun e mem => (inv.edges e mem).files
  have shape := Quiet.shape_of_invariant inv
  obtain ⟨dir, atRoot⟩ := Option.isSome_iff_exists.mp shape.directory
  have rootMd := Files.root_metadata_history inv.reached past
  rcases literal with rfl | rfl
  · obtain ⟨same, regular⟩ := resolve_root_file shape.root dir atRoot rootMd rfl rfl (by decide)
      (show Path.parse [47,109] = ⟨true,[Llama2c.ckptName],false⟩ by rfl')
      (by decide +kernel) (shape.name dir atRoot) (fun m atFile => (shape.model m atFile).1) resolved
    exact ⟨.inl same, regular⟩
  · have token := (Files.exec_directory inv.reached past dir atRoot).2
    have mdAt := (Files.exec_tokenizer inv.reached past).1
    obtain ⟨same, regular⟩ := resolve_root_file shape.root dir atRoot rootMd rfl rfl (by decide)
      (show Path.parse [47,116] = ⟨true,[Llama2c.tokName],false⟩ by rfl')
      (by decide +kernel) (fun _ hit => Option.some.inj (hit.symm.trans token))
      (fun m mAt => Option.some.inj (mAt.symm.trans mdAt) ▸ rfl) resolved
    exact ⟨.inr same, regular⟩

end ProvableZdr.Gate.Proof.Extra.ChildTrack
