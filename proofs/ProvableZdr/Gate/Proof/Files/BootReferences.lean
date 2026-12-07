import ProvableZdr.Gate.Proof.Files.References
import ProvableZdr.Gate.Proof.PrivateWrites
import ProvableZdr.Gate.LinuxLemmas.LoadInit

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Loader

private def dirBound (n : Nat) (p : FileId × Directory) : Bool :=
  p.1 < n && p.2.parent < n && p.2.entries.toList.all fun e =>
    match e.2 with | .known id => id < n | _ => true

theorem boot_tree_bound (minor : Nat) : BoundedTree 7 (bootRoot gateElf minor).tree := by
  have contents : (bootRoot gateElf minor).tree.contents.keys = [3,4,5,6] := rfl
  have metaKeys : (bootRoot gateElf minor).tree.metadata.keys = [0,1,2,3,4,5,6] := rfl
  have dirs : (bootRoot gateElf minor).tree.directories.toList.all (dirBound 7) = true := by
    change (bootRoot gateElf 0).tree.directories.toList.all (dirBound 7) = true
    decide +kernel
  refine ⟨?_,?_,?_⟩
  · rw [contents]; decide
  · rw [metaKeys]; decide
  · intro p mem
    have good := List.all_eq_true.mp dirs p mem
    simp only [dirBound,Bool.and_eq_true,decide_eq_true_eq] at good
    refine ⟨good.1.1,good.1.2,?_⟩
    intro e member id eq
    simpa [eq] using List.all_eq_true.mp good.2 e member

private abbrev regMeta := metadata .regular 0o555
private abbrev rootMeta := {metadata .directory 0o755 with linkCount := 3}

local macro "rootSearch" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `ProvableZdr.Gate.Proof.Files.Lookup `ProvableZdr.Gate.Proof.Files.root_search))

private theorem init_path (minor : Nat) (ctx : FsContext) (cred : Credentials)
    (uid : cred.fsuid = 0) :
    (bootRoot gateElf minor).tree.resolve ctx cred "/init".toUTF8.toList .follow = .found 3 regMeta := by
  let fs := (bootRoot gateElf minor).tree
  let dir := ((bootRoot gateElf 0).tree.directories.get? 0).getD {parent := 0, entries := {}}
  have hd : fs.directories.get? 0 = some dir := rfl
  have root : fs.root? = some 0 := rfl
  have md : fs.metadata.get? 0 = some rootMeta := rfl
  have found : dir.entries.get? "init".toUTF8.toList = some (.known 3) := by
    have witness : (dir.entries.get? "init".toUTF8.toList).bind (fun | .known id => some id | _ => none) = some 3 := by decide +kernel
    cases h : dir.entries.get? "init".toUTF8.toList with
    | none => rw [h] at witness; contradiction
    | some e => rw [h] at witness; cases e <;> simp_all
  have entry : fs.metadata.get? 3 = some regMeta := rfl
  have search := rootSearch fs dir cred hd md uid
  change fs.resolve ctx cred "/init".toUTF8.toList .follow = _
  unfold FileSystem.resolve FileSystem.resolveFrom
  have bytes : "/init".toUTF8.toList = [47,105,110,105,116] := by decide +kernel
  have name : "init".toUTF8.toList = [105,110,105,116] := by decide +kernel
  rw [bytes]
  rw [name] at found
  have parsed : Path.parse [47,105,110,105,116] = ⟨true,[[105,110,105,116]],false⟩ := by
    apply congrArg (fun comps => Path.mk true comps false)
    decide +kernel
  simp (config := {decide := true}) only [parsed,root,ite_false,ite_true]
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.FileSystem.Resolve `LinuxUser.FileSystem.walk))))
  simp only [search,show ([105,110,105,116] : List UInt8) ≠ Path.dot by decide +kernel,
    show ([105,110,105,116] : List UInt8) ≠ Path.dotDot by decide +kernel,
    show ¬ ([105,110,105,116] : List UInt8).length > nameMax by decide +kernel,ite_false,List.isEmpty_nil,
    Bool.and_false,Bool.false_and,Bool.not_false,Bool.true_or,Bool.and_true,ite_true,Id.run]
  simp only [pure,bind,Pure.pure,Bind.bind,found,entry]
  rfl

private def kindBound (n : Nat) (kind : AddressSpace.BackingKind) : Prop :=
  match kind with | .privateFile f | .sharedFile f _ => f.file < n | _ => True

def regionsBelow (n : Nat) (space : AddressSpace) : Prop :=
  ∀ {i : Nat} {r : AddressSpace.Region}, space.regions[i]? = some r → kindBound n r.kind

private theorem advanceBound {n kind} (prior : kindBound n kind) (offset : Nat) :
    kindBound n (kind.advance offset) := by
  cases kind <;> exact prior

private theorem partBound {n r part first start count i}
    (prior : kindBound n (r : AddressSpace.Region).kind)
    (mem : (i,part) ∈ r.outside first start count) : kindBound n part.kind := by
  by_cases far : first + r.pageCount ≤ start ∨ start + count ≤ first
  · simp [AddressSpace.Region.outside,far] at mem
    exact mem.2 ▸ prior
  · simp [AddressSpace.Region.outside,far] at mem
    rcases mem with l | r'
    · rw [l.2.2]; exact advanceBound prior _
    · rw [r'.2.2]; exact advanceBound prior _

theorem regions_mapFresh {n im} (prior : regionsBelow n (im : Loader.Image).space)
    (start pages : Nat) (perm : AddressSpace.Permissions) (runs : List (Nat × List UInt8))
    (kind : AddressSpace.BackingKind) (down : Bool) (small : kindBound n kind) :
    regionsBelow n (mapFresh im start pages perm runs kind down).space := by
  rw [VM.mapFresh_space]
  intro i r found
  unfold AddressSpace.mapPages at found
  by_cases zero : pages = 0
  · rw [VM.mapRegion_zero _ _ _ _ zero] at found
    exact prior found
  · rw [VM.mapRegion_regions _ _ _ _ zero, Std.TreeMap.getElem?_insert] at found
    split at found
    · cases found; exact small
    · rcases VM.getElem?_foldl_insert _ _ found with mem | absent
      · obtain ⟨⟨_,old⟩,oldFound,part⟩ := List.mem_flatMap.mp mem
        exact partBound (prior (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp oldFound)) part
      · simp at absent

theorem regions_loader (exe : Executable) (arg : Loader.Input) (cfg : Launch) (choice : Choice) (n : Nat) :
    regionsBelow n (Loader.image exe arg cfg choice).space := by
  have stack : regionsBelow n (VM.stackImage exe arg cfg choice).space := by
    apply regions_mapFresh (kind := .privateAnonymous)
    · intro _ _ found; contradiction
    · trivial
  have segBound (im : Loader.Image) (seg : LoadSegment) (prior : regionsBelow n im.space) :
      regionsBelow n (mapSegment exe im seg).space := by
    have file : regionsBelow n (mapFile exe im seg).space := by
      rw [VM.mapFile_eq]
      split
      · apply regions_mapFresh @prior; trivial
      · exact @prior
    unfold mapSegment mapBss
    split
    · intro i reg lookup
      exact regions_mapFresh (im := mapFile exe im seg) @file _ _ _ _ .privateAnonymous false trivial lookup
    · exact @file
  have fold (segs : List LoadSegment) (im : Loader.Image) (base : regionsBelow n im.space) :
      regionsBelow n (segs.foldl (fun im seg => mapSegment exe im (seg.shift (bias exe choice))) im).space := by
    induction segs generalizing im with
    | nil => exact @base
    | cons seg _ ih => exact ih _ (segBound _ _ @base)
  intro i reg lookup
  rw [VM.image_eq_stack] at lookup
  exact fold exe.loads _ @stack lookup

private theorem init_bound {p exe argv envp cfg boot choice s minor}
    (isFresh : LinuxLemmas.Fresh boot) (static : exe.interpreterHeader = none)
    (loaded : (Loader.loadInit p exe argv envp cfg boot choice).toOption = some s)
    (tree : boot.fileSystem = (bootRoot gateElf minor).tree)
    (cwd : boot.fsContext.currentDirectory < 7) : BoundedReferences 7 s.external := by
  obtain rfl := LinuxLemmas.loadInit_build_fresh_static isFresh static loaded
  constructor
  · change BoundedTree 7 boot.fileSystem
    exact tree ▸ boot_tree_bound minor
  · rintro ⟨sid,ct⟩ mem
    change (sid,ct) ∈ [((⟨0⟩ : FsContextId),boot.fsContext)] at mem
    cases List.mem_singleton.mp mem
    exact cwd
  · intro _ mem; exact nomatch mem
  · rintro ⟨sid,space⟩ mem
    change (sid,space) ∈ [(⟨0⟩,(Loader.image exe _ _ choice).space)] at mem
    cases List.mem_singleton.mp mem
    refine ⟨?_, ⟨?_, ?_⟩⟩
    · intro f found
      change (match boot.fileSystem.resolve boot.fsContext _ "/init".toUTF8.toList .follow with
        | .found i m => if m.kind == .regular then some i else none | _ => none) = some f at found
      rw [tree,init_path _ _ _ rfl] at found
      cases found
      decide
    · intro i h; exact nomatch (show (none : Option FileId) = some i from h)
    · rintro ⟨i,r⟩ member
      exact regions_loader exe _ _ choice 7 (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp member)
  · intro _ mem; exact nomatch mem

theorem boot_references {b s} (loaded : sBoot installed gateElf b = some s) :
    BoundedReferences 7 s.external := by
  unfold sBoot at loaded
  cases exe : readExecutable gateElf with
  | error err => simp [exe,Except.toOption] at loaded
  | ok image =>
    simp only [exe,Except.toOption] at loaded
    exact init_bound (p := P) (exe := image) (argv := b.arguments) (envp := b.environmentOptions)
      (choice := b.choice) (cfg := _) (boot := _) (minor := b.minor) (isFresh := ⟨rfl, rfl, rfl⟩)
      (static := LinuxLemmas.gate_static exe) loaded rfl (by exact Nat.zero_lt_succ 6)

end ProvableZdr.Gate.Proof.Files
