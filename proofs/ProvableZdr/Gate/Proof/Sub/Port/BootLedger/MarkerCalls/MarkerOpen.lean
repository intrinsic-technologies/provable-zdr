import ProvableZdr.Gate.Proof.Machine.ChildCaseSteps
import ProvableZdr.Gate.Proof.Machine.Pid1ForkDescriptors
import ProvableZdr.Gate.Proof.Machine.Pid1Install
import ProvableZdr.Gate.Contracts.Boot.OpenPrepare
import ProvableZdr.Gate.Contracts.Boot.NsmPath
import ProvableZdr.Gate.Contracts.Boot.FileShape
import ProvableZdr.Gate.Contracts.Boot.Literal
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.MarkerCalls.Fresh

/-! # Boot ledger: the marker `open` keeps `MarkerOnly`

PID 1's `open("/.zdr-eif", O_RDONLY|O_CLOEXEC)` resolves to the marker (inode 6), so the one
description it may install selects `.file 6`; on failure no descriptor appears.

A copy (with the slot table replaced by `MarkerOnly`) of the open-path lemmas of
`Machine/Pid1Cases.lean` (section `OpenSlots`: `OpenTree` … `direct_open`), whose module lies
outside the boot ledger's import closure. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs
open LinuxUser.Syscalls
open ProvableZdr.Gate.Contracts.Reply

namespace K2aMarkerOpen
open LinuxUser.Syscalls.Files

private abbrev markerName : List UInt8 := [46,122,100,114,45,101,105,102]
private abbrev devName : List UInt8 := [100,101,118]
private abbrev nsmName : List UInt8 := [110,115,109]
private abbrev rootMd := {metadata .directory 0o755 with linkCount := 3}

/-- File and directory entries preserved from boot by the archived file contracts. -/
private structure OpenTree (fs : FileSystem) (minor : Nat) : Prop where
  shape : ModelFileShape fs
  rootMeta : fs.metadata.get? 0 = some rootMd
  markerMeta : fs.metadata.get? 6 = some (metadata .regular 0o444)
  devMeta : fs.metadata.get? 1 = some (metadata .directory 0o755)
  nsmMeta : fs.metadata.get? 2 = some (Boot.nsmMetadata minor)
  rootNames : ∀ d, fs.directories.get? 0 = some d →
    d.entries.get? markerName = some (.known 6) ∧ d.entries.get? devName = some (.known 1)
  devDir : ∃ d, fs.directories.get? 1 = some d ∧ d.entries.get? nsmName = some (.known 2)

private theorem openTree_history {h s} (reach : Reached installed h s)
    (files : ∀ e ∈ h, OnlyModelFile e) :
    ∃ minor, Driver.validDynamicMinor minor = true ∧ OpenTree s.external.fileSystem minor := by
  induction reach with
  | @boot b s ok loaded =>
    have tree := (Files.boot_files loaded).1
    refine ⟨b.minor, ok.2.1, Boot.loaded_file_shape loaded, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
    obtain ⟨minor, valid, old⟩ := ih (fun e mem => files e (List.mem_append_left _ mem))
    have last := files ⟨before,d,after,es⟩ (by simp)
    have shape := shape_after last
    obtain ⟨_,_,_,_,_,metas,_,dirs,names,_⟩ := last
    refine ⟨minor, valid, shape, (metas 0 (by decide)).symm.trans old.rootMeta,
      (metas 6 (by decide)).symm.trans old.markerMeta, (metas 1 (by decide)).symm.trans old.devMeta,
      (metas 2 (by decide)).symm.trans old.nsmMeta, ?_, ?_⟩
    · intro dir atDir
      obtain ⟨prev, atPrev, _, _, keep, _⟩ := names dir atDir
      obtain ⟨marker, dev⟩ := old.rootNames prev atPrev
      exact ⟨(keep _ (by decide +kernel)).symm.trans marker, (keep _ (by decide +kernel)).symm.trans dev⟩
    · obtain ⟨dev, got, nsm⟩ := old.devDir
      exact ⟨dev, (dirs 1 (by decide)).symm.trans got, nsm⟩

private inductive OpenPath where
  | marker | nsm | model

private def OpenPath.bytes : OpenPath → List UInt8
  | .marker => 47 :: markerName
  | .nsm => [47,100,101,118,47,110,115,109]
  | .model => [47,109]

private def OpenPath.found (p : OpenPath) (fs : FileSystem) (minor file : Nat)
    (md : FileMetadata) : Prop :=
  match p with
  | .marker => file = 6 ∧ md.kind = .regular
  | .nsm => file = 2 ∧ md = Boot.nsmMetadata minor
  | .model => file = 7 ∧ fs.metadata.get? 7 = some md ∧ md.kind = .regular

private def OpenPath.resolved (p : OpenPath) (fs : FileSystem) (minor : Nat) :
    ResolveResult → Prop
  | .found file md => p.found fs minor file md
  | .absent .. => p = .model ∧ fs.metadata.get? 7 = none
  | _ => True

local macro "searchOpenDir" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `LinuxUser.FileSystem.Resolve `LinuxUser.FileSystem.searchableDirectory))
local macro "walkOpenDir" : tactic => do
  let walk := Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.FileSystem.Resolve `LinuxUser.FileSystem.walk)
  return ← `(tactic| unfold $walk)

private theorem paths_resolve {fs minor} (tree : OpenTree fs minor) (p : OpenPath)
    (start : Nat) (c : Credentials) (policy : FinalComponentPolicy) :
    p.resolved fs minor (fs.resolveFrom start c p.bytes policy) := by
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
  have parsed : Path.parse p.bytes = ⟨true, names p, false⟩ := by
    cases p <;> apply congrArg (fun parts => Path.mk true parts false) <;> decide +kernel
  have ne : p.bytes.isEmpty = false := by cases p <;> decide +kernel
  have nz : p.bytes.contains 0 = false := by cases p <;> decide +kernel
  have bound : ¬ p.bytes.length + 1 > pathMax := by cases p <;> decide +kernel
  simp only [FileSystem.resolveFrom, ne, nz, bound, parsed,
    Bool.false_eq_true, ↓reduceIte, tree.shape.root]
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
    repeat' first | exact ⟨rfl,rfl⟩ | trivial | split
  case nsm =>
    simp only [dev, tree.devMeta]
    change OpenPath.nsm.resolved fs minor ((privconst% LinuxUser.FileSystem.Resolve LinuxUser.FileSystem.walk)
      fs c policy maxSymlinks 1 [nsmName] false)
    walkOpenDir
    rw [devSearch]
    simp (config := {decide := true}) only [↓reduceIte, List.isEmpty_nil, Bool.and_false,
      Bool.false_and, Bool.false_eq_true, pure, bind, Pure.pure, Bind.bind, nsm, tree.nsmMeta]
    simp only [show (Boot.nsmMetadata minor).kind = .device (.known .character ⟨10, minor⟩) from rfl]
    repeat' first | exact ⟨rfl,rfl⟩ | trivial | split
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
      cases root.complete <;> first | trivial | exact ⟨rfl,absent⟩
    | some e =>
      obtain rfl := tree.shape.name _ rootAt _ entry
      cases at7 : fs.metadata.get? 7 with
      | none => simp only [at7]; trivial
      | some md =>
        have reg := (tree.shape.model md at7).1
        simp only [at7, reg]
        repeat' first | exact ⟨rfl,at7,reg⟩ | trivial | split

private def OpenPath.lookupOk (p : OpenPath) (fs : FileSystem) (minor : Nat) (req : Open.Request) :
    Open.LookupResult → Prop
  | .existing file md => p.found fs minor file md
  | .creatable .. => (p = .model ∧ fs.metadata.get? 7 = none) ∧ req.creates = true
  | _ => True

private theorem lookup_paths {k : KernelData} {minor} (tree : OpenTree k.fileSystem minor)
    (p : OpenPath) (rs : Open.Resources) (req : Open.Request) :
    p.lookupOk k.fileSystem minor req (Open.lookup k rs req p.bytes) := by
  unfold Open.lookup
  split <;> try trivial
  rename_i start _
  split <;> try trivial
  have resolved := paths_resolve tree p start rs.credentials req.finalComponentPolicy
  split <;> try trivial
  all_goals
    rename_i walk
    rw [walk] at resolved
    repeat' first
      | exact resolved
      | trivial
      | (exact ⟨resolved, by simpa using (show ¬ (!req.creates) = true by assumption)⟩)
      | split

private def OpenPath.stored (p : OpenPath) (s : KernelState) (addr : Nat) : Prop :=
  memory s pid1 addr (p.bytes ++ [0]).length = some (octets (p.bytes ++ [0]))

private theorem stored_bytes {p : OpenPath} {s : KernelState} {t sp addr}
    (found : s.external.task? pid1 = some t) (space : s.external.space? t.space = some sp)
    (stored : p.stored s addr) :
    (sp.readPrefix s.external.backing .read addr (p.bytes ++ [0]).length).bytes = p.bytes ++ [0] := by
  simp only [OpenPath.stored, memory, found, space, bind, Option.bind] at stored
  split at stored <;> try contradiction
  simpa [octets] using congrArg (fun b : ByteArray => b.data.toList) (Option.some.inj stored)

/-- The byte after the terminator can share the kernel’s last eight-byte probe. A mapped
page containing that entire probe precludes a stack-growth retry. -/
private theorem direct_path_check {p : OpenPath} {ctx : Context} {t sp addr}
    (active : ctx.kernel.currentTask? = some t) (vm : ctx.kernel.space? t.space = some sp)
    (bytes : (sp.readPrefix ctx.kernel.backing .read addr (p.bytes ++ [0]).length).bytes = p.bytes ++ [0])
    (within : addr % 4096 + 16 ≤ 4096) :
    (checkUserString addr pathMax).run ctx = .ok ((),ctx) := by
  let allBytes := (sp.readPrefix ctx.kernel.backing .read addr pathMax).bytes
  have take : allBytes.take (p.bytes ++ [0]).length = p.bytes ++ [0] :=
    (VM.readPrefix_take _ _ _ _ _ _ (show (p.bytes ++ [0]).length ≤ pathMax by cases p <;> decide +kernel)).symm.trans bytes
  have nul : allBytes.idxOf? 0 = some p.bytes.length := by
    rw [← List.take_append_drop (p.bytes ++ [0]).length allBytes, take]
    cases p <;> rfl
  have read := (Crypto.readPrefix_bytes _ _).mp bytes ⟨0, by simp⟩
  have mapped : sp.mappings.contains (addr / BackingStore.pageSize) = true := by
    cases hit : sp.mappingAt? addr with
    | none =>
      simp only [Nat.add_zero, AddressSpace.readByte?, AddressSpace.resolve, hit, Option.bind_none] at read
      cases read.2
    | some m =>
      apply Std.TreeMap.contains_iff_mem.mpr
      apply Std.TreeMap.mem_iff_isSome_getElem?.mpr
      rw [LinuxUserProofs.Memory.getElem?_mappings]
      change (sp.mappingAt? addr).isSome = true
      rw [hit]; rfl
  let word := 8 * (p.bytes.length / 8 + 1)
  have small : word ≤ 16 := by cases p <;> decide +kernel
  have outcome : StackGrowth.accessOutcome ctx.kernel t.space ((ctx.kernel.limits? t).getD {})
      .read addr word = .notStack := by
    unfold StackGrowth.accessOutcome
    simp only [vm]
    split
    · rename_i short
      unfold StackGrowth.outcome
      rw [vm]
      have page : (addr + sp.accessiblePrefix ctx.kernel.backing .read addr word) / BackingStore.pageSize =
          addr / BackingStore.pageSize := by change _ / 4096 = _ / 4096; omega
      simp only [page, mapped, ite_true]
    · rfl
  unfold checkUserString
  simp only [StateT.run_bind, StateT.run_get, pure_bind, active, vm]
  rw [show (sp.readPrefix ctx.kernel.backing .read addr pathMax).bytes.idxOf? 0 = _ from nul]
  simp only [show 8 * (p.bytes.length / 8 + 1) ≤ pathMax by change word ≤ 4096; omega, ite_true]
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Monad `LinuxUser.Syscalls.checkStackGrowthFor))))
  dsimp only [word] at outcome
  simp only [StateT.run_bind, StateT.run_get, pure_bind, vm, outcome]
  split <;> rfl

private theorem direct_open {ctx : Context} {req : Open.Request}
    (checked : (checkUserString req.pathAddress pathMax).run ctx = .ok ((),ctx))
    (sid start count remaining) :
    req.execute.run ctx ≠ .error (.input (.grewStack sid start count remaining)) := by
  intro bad
  simp only [Open.Request.execute, StateT.run_bind, StateT.run_get, pure_bind] at bad
  cases resources : Open.Resources.read.run ctx with
  | error stop =>
    rw [resources] at bad
    cases bad
    exact (privconst% ProvableZdr.Gate.Proof.Files.CreateDispatch ProvableZdr.Gate.Proof.Files.resources_no_growth)
      _ _ _ _ _ resources
  | ok pair =>
    obtain ⟨rs,mid⟩ := pair
    have eq := (Files.open_resources_of_ok resources).1
    subst mid
    have tail (bad : (Open.Choice.read ctx.kernel rs req >>= fun choice =>
        applyEffect (Open.effect ctx.kernel rs req choice)).run ctx =
        .error (.input (.grewStack sid start count remaining))) : False := by
      rw [StateT.run_bind] at bad
      cases read : (Open.Choice.read ctx.kernel rs req).run ctx with
      | error stop =>
        rw [read] at bad
        cases bad
        exact Files.open_choice_no_growth _ _ _ _ _ _ _ _ read
      | ok pair => rw [read] at bad; cases pair; contradiction
    rw [resources] at bad
    dsimp only [bind, Except.bind] at bad
    split at bad
    · simp only [StateT.run, StateT.bind] at bad
      change checkUserString req.pathAddress pathMax ctx = .ok ((),ctx) at checked
      rw [checked] at bad
      exact tail bad
    · exact tail bad

/-- `MarkerOnly` after installing a description of the marker in PID 1's table. -/
theorem marker_installed {s : KernelState} {k : KernelData} {init : Task}
    (old : Boot.MarkerOnly {s with external := k}) (found : k.task? pid1 = some init)
    {fd : Nat} {file : OpenFile} (flag : Bool) (six : file.target = .file 6) :
    Boot.MarkerOnly {s with external := k.installOpenFile init.fileTable fd file flag} := by
  intro n f now
  cases tabled : k.fileTable? init.fileTable with
  | none =>
    have tbl : (k.installOpenFile init.fileTable fd file flag).fileTable? init.fileTable = none := by
      change (k.modifyFileTable init.fileTable
        (·.insert fd ⟨k.freshOpenFile, flag⟩)).fileTable? init.fileTable = none
      rw [fileTable?_modifyFileTable, if_pos rfl, tabled]
      rfl
    have task : (k.installOpenFile init.fileTable fd file flag).task? pid1 = some init := found
    simp only [descriptorFile?, Option.bind_eq_bind, task, Option.bind_some, tbl,
      Option.bind_none] at now
    cases now
  | some table =>
    rw [descriptorFile?_installed s k found tabled fd file flag n] at now
    split at now
    · cases now; exact six
    · exact old n f now

/-- An open of the marker path keeps `MarkerOnly`: the opened target is the marker, creation is
impossible (the marker exists), and a failure leaves the descriptors. -/
theorem choice_marker {s : KernelState} {t minor} {rs : Open.Resources} {req : Open.Request}
    (tree : OpenTree s.external.fileSystem minor) (old : Boot.MarkerOnly s)
    (found : s.external.task? pid1 = some t) (tableId : rs.fileTableId = t.fileTable)
    (copied : copyPath rs.space s.external.backing req.pathAddress = .copied OpenPath.marker.bytes)
    (choice : Open.Choice s.external rs req) :
    Boot.MarkerOnly {s with external := (Open.effect s.external rs req choice).kernel} := by
  have pathEq {path} (ok : Open.prepare s.external rs req = .ready path) :
      path = OpenPath.marker.bytes := by
    unfold Open.prepare at ok
    rw [copied] at ok
    repeat' first | contradiction | (cases ok; rfl) | split at ok
  have lookup := lookup_paths tree .marker rs req
  have back {mid : KernelData} (quiet : Quiet s.external mid) :
      Boot.MarkerOnly {s with external := mid} :=
    Boot.K2a.markerOnly_back (s := s) (u := {s with external := mid}) (.of_kept quiet.kept) old
  have installed {mid : KernelData} (quiet : Quiet s.external mid) (fd : Nat)
      (target : OpenTarget) (six : target = .file 6) :
      Boot.MarkerOnly {s with external := (mid.installOpenFile rs.fileTableId fd
        ⟨target, 0, Open.openStatus req.flags⟩ (req.flags &&& OpenFlags.O_CLOEXEC != 0))} := by
    rw [tableId]
    exact marker_installed (back quiet)
      (by simpa only [KernelData.task?, quiet.tasks] using found) _ six
  cases choice with
  | openedExisting res path prep file md hit _ target next opened =>
    obtain rfl := pathEq prep
    rw [hit] at lookup
    change OpenPath.marker.found s.external.fileSystem minor file md at lookup
    obtain ⟨rfl, regular⟩ := lookup
    have targetEq : target = .file 6 := by
      unfold Open.openTarget at opened
      rw [regular] at opened
      split at opened <;> cases opened <;> rfl
    have same := (Opens.opened_source opened).1
    subst next
    simp only [Open.effect, Files.truncate_on_open_eq]
    split
    · exact installed (Opens.Quiet.truncate _ _ _ _) _ _ targetEq
    · exact installed (.refl _) _ _ targetEq
  | created res path prep parent name md hit inode _ =>
    obtain rfl := pathEq prep
    rw [hit] at lookup
    obtain ⟨⟨bad, _⟩, _⟩ := lookup
    cases bad
  | failed err why =>
    apply Boot.K2a.markerOnly_back (s := s) (Pid1SlotsBack.of_kept (Quiet.kept ?_)) old
    cases why <;> first
      | exact Quiet.same
      | exact Quiet.refl _
      | (rename_i stage; cases stage <;> first | exact Quiet.refl _ | exact Opens.Quiet.truncateContents _ _ _)

/-- The handler of an `open` of the marker path keeps `MarkerOnly`. -/
theorem marker_for_path {s : KernelState} {t minor} {raw : RawArguments} {answers cpu r}
    (tree : OpenTree s.external.fileSystem minor) (old : Boot.MarkerOnly s)
    (current : s.external.current = some pid1) (found : s.external.task? pid1 = some t)
    (stored : OpenPath.marker.stored s raw.arg1.toNat) (within : raw.arg1.toNat % 4096 + 16 ≤ 4096)
    (ran : Syscalls.execute s.external 2 raw answers cpu = .ok r) :
    Boot.MarkerOnly {s with external := r.kernel} := by
  let req := (Open.Arguments.decode raw).toRequest
  have active : s.external.currentTask? = some t := by simp [KernelData.currentTask?, current, found]
  refine (Walk.dispatch_keeps (Φ := fun k => Boot.MarkerOnly {s with external := k}) (post := fun _ => True)
    (handler := Handler.returning fun args => growingStacks (Open.execute (Open.Arguments.decode args)))
    rfl (fun k u handled old => Boot.K2a.markerOnly_back (s := {s with external := k})
      (u := {s with external := u}) (.of_replied handled.replied) old) (fun body => ?_) ran).1
  obtain ⟨_, inner, _⟩ := Walk.returning_run body
  have hasSpace : ∃ sp, s.external.space? t.space = some sp := by
    cases hit : s.external.space? t.space with
    | none => simp [OpenPath.stored, memory, found, hit] at stored
    | some sp => exact ⟨sp, rfl⟩
  obtain ⟨sp, vm⟩ := hasSpace
  have bytes := stored_bytes found vm stored
  have checked := direct_path_check (ctx := ⟨s.external,answers,[],some [],cpu⟩) active vm bytes within
  obtain ⟨last, direct, same⟩ := Files.body_at_first_attempt req.execute (direct_open checked) inner
  obtain ⟨rs, choice, ⟨mid, read⟩, actual, _⟩ := Files.open_run_effect direct
  obtain ⟨_, caller, cur, _, idEq, spaceAt, tableAt, _⟩ := Files.open_resources_of_ok read
  have callerEq : caller = t := Option.some.inj (cur.symm.trans active)
  subst caller
  change s.external.currentSpace? = some rs.space at spaceAt
  have vm' : s.external.space? t.space = some rs.space := by
    simpa only [KernelData.currentSpace?, active, Option.bind_some] using spaceAt
  have copy := (privconst% ProvableZdr.Gate.Contracts.Boot.OpenPrepare ProvableZdr.Gate.Proof.Boot.copy_terminated)
    OpenPath.marker.bytes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (stored_bytes found vm' stored)
  rw [← same, actual]
  exact ⟨choice_marker tree old found idEq copy choice, trivial⟩

/-- PID 1's marker `open` (path pointer `0x4070f2`, the marker literal) keeps `MarkerOnly`. -/
theorem marker_open {h s w answers r} (inv : Invariant installed h s w)
    (call : KernelData.PendingSyscall s.external pid1)
    (ptr : (Engine.syscallArguments call.entry.context).arg1.toNat = 0x4070f2)
    (old : Boot.MarkerOnly s)
    (ran : Syscalls.execute s.external 2 (Engine.syscallArguments call.entry.context) answers
      (Engine.cpuInfo P) = .ok r) :
    Boot.MarkerOnly {s with external := r.kernel} := by
  obtain ⟨current, found, _⟩ := pendingSyscall_lookup call
  obtain ⟨minor, _, tree⟩ := openTree_history inv.reached (fun e mem => (inv.edges e mem).files)
  have lit := Boot.literal_at inv.endpoint.refined.machine.images found .markerPath
  have size : (Boot.Literal.markerPath.bytes).size = 10 := by decide +kernel
  have path : memory s pid1 0x4070f2 10 = some ("/.zdr-eif".toUTF8.push 0) := by
    unfold bytesAt at lit
    rw [size] at lit
    exact lit
  refine marker_for_path tree old current found ?_ (by rw [ptr]; decide) ran
  rw [ptr]
  simpa only [OpenPath.stored, show (OpenPath.marker.bytes ++ [0]).length = 10 by decide +kernel,
    show octets (OpenPath.marker.bytes ++ [0]) = "/.zdr-eif".toUTF8.push 0 by decide +kernel] using path

end K2aMarkerOpen
end ProvableZdr.Gate.Proof
