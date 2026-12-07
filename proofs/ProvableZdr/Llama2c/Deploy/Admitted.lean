import ProvableZdr.Llama2c.Deploy.Executable
import ProvableZdr.Llama2c.Deploy.Root
import ProvableZdr.Spec.Gate.Statements
import LinuxUserProofs.VM.Launch
import LinuxUserProofs.VM.LoadStack

namespace ProvableZdr.Llama2c.Deploy.Admitted
open LinuxUser LinuxUser.Loader LinuxUserPrelude LinuxUserProofs.VM ProvableZdr.Spec ProvableZdr.Spec.Llama2c
open ProvableZdr.Spec.Llama2c ProvableZdr.Llama2c.Deploy

set_option maxRecDepth 8192

/-- The engine ELF has no `PT_INTERP`: the loader opens no interpreter for it. -/
private theorem static : program.interpreterHeader = none :=
  Option.isNone_iff_eq_none.mp (by decide +kernel)

private theorem limits_complete {lim : ResourceLimits} (h : lim.isComplete = true) :
    (limits lim).isComplete = true := by
  rw [ResourceLimits.isComplete, List.all_eq_true] at h ⊢
  intro k hk
  simp [limits, Std.TreeMap.contains_insert, h k hk]

section
variable (lim : ResourceLimits) (fs : Gate.RootImage) (sys user : List UInt8)
private abbrev launch := deployment lim fs sys user

private theorem stack_limit : (launch lim fs sys user).stackLimit? = some deployStackLimit := by
  change ((ResourceLimits.limit (limits lim) RLIMIT_STACK).map _).toOption = _
  simp only [ResourceLimits.limit, limits, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert,
    RLIMIT_STACK, RLIMIT_DATA, RLIMIT_NOFILE, RLIMIT_AS, RLIMIT_CORE]
  rfl

private theorem as_limit : (launch lim fs sys user).limit? RLIMIT_AS = some asLimit := by
  change ((ResourceLimits.limit (limits lim) RLIMIT_AS).map _).toOption = _
  simp only [ResourceLimits.limit, limits, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert,
    RLIMIT_DATA, RLIMIT_AS]
  rfl

private theorem data_limit : (launch lim fs sys user).limit? RLIMIT_DATA = some dataLimit := by
  change ((ResourceLimits.limit (limits lim) RLIMIT_DATA).map _).toOption = _
  simp only [ResourceLimits.limit, limits, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert_self]
  rfl

private abbrev reference := deployment ResourceLimits.unlimited ⟨FileSystem.empty, {}, Gate.rootCapacityBytes⟩ [] []

private theorem stack_eq : (launch lim fs sys user).stackLimit = reference.stackLimit := by
  unfold Launch.stackLimit
  rw [stack_limit]
  rfl

private theorem layout_eq : layout program input (launch lim fs sys user) choice =
    layout program input reference choice := by
  unfold layout Launch.execStackLimit
  rw [stack_eq]
  rfl

private theorem accepted (complete : lim.isComplete = true)
    (inheritance : inheritedFailure (launch lim fs sys user).inherited = none) :
    failure program input (launch lim fs sys user) choice none = none := by
  let l := launch lim fs sys user
  let ly := layout program input reference choice
  have base : failure program input reference choice none = none := by decide +kernel
  have limitChecks : limitFailure program l ly none = limitFailure program reference ly none := by
    unfold limitFailure
    rw [as_limit, data_limit]
    rfl
  have comp : l.inherited.limits.isComplete = true := limits_complete complete
  unfold Loader.failure Layout.failure Layout.launchFailure Layout.imageFailure at base ⊢
  rw [layout_eq, inheritance, comp, limitChecks, stack_limit]
  have stack : l.execStackLimit = reference.execStackLimit := stack_eq ..
  rw [show (launch lim fs sys user).stackLimit = reference.stackLimit from stack_eq .., stack]
  exact base

private theorem stack_room (tid : Tid)
    (loaded : load P program input (launch lim fs sys user) choice tid =
      .ok (build P program input (launch lim fs sys user) choice tid none)) :
    StackRoom (build P program input (launch lim fs sys user) choice tid none) engineStackBytes := by
  let s := build P program input (launch lim fs sys user) choice tid none
  obtain ⟨space, hspace, mapped⟩ := stack_mapped possible loaded static
  obtain ⟨task, htask, _, taskSpace, _⟩ := build_task program input (launch lim fs sys user) choice tid none
  let sp := (layout program input reference choice).stackPointer
  have rsp : (Machine.ThreadContext.capture s).get .rsp = BitVec.ofNat 64 sp := by
    change BitVec.ofNat 64 (layout program input (launch lim fs sys user) choice).stackPointer = _
    rw [layout_eq]
  have room : (layout program input (launch lim fs sys user) choice).bottom + engineStackBytes ≤ sp := by
    rw [layout_eq]
    decide +kernel
  have below : sp < (layout program input (launch lim fs sys user) choice).top := by
    rw [layout_eq]
    decide +kernel
  have fit : sp < 2^64 := by decide +kernel
  unfold StackRoom
  rw [rsp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit]
  refine ⟨by omega, by decide +kernel, space, ?_, fun off ho => ?_⟩
  · simp [KernelData.currentSpace?, KernelData.currentTask?, build_current, htask, taskSpace, hspace]
  · obtain ⟨m, hm, perm, down, page, held, bound⟩ := mapped (sp - engineStackBytes + off)
      (by omega) (by omega)
    exact ⟨m, hm, down, by rw [perm]; rfl, by simp [held, BackingStore.allocated, bound]⟩

private theorem source_valid (hs : promptOk sys) (hu : promptOk user) :
    ({buffers := [⟨0, stdin sys user⟩]} : Pipe).valid = true := by
  have hs' : sys.length ≤ 510 := hs.1
  have hu' : user.length ≤ 510 := hu.1
  simp [Pipe.valid, stdin, Pipe.maxCachedPages, Pipe.slots, Pipe.pageSize, Pipe.openDescriptionLimit,
    BackingStore.pageSize, List.isEmpty_eq_false_iff]
  omega

private theorem descriptors_at (tid : Tid) :
    let l := launch lim fs sys user
    let s := build P program input l choice tid none
    ∃ task table, s.external.task? tid = some task ∧ s.external.fileTable? task.fileTable = some table ∧
      table.descriptors.toList = (closeOnExec l.inherited).1.descriptors.toList ∧
      min nofileLimit table.minCapacity = min nofileLimit (closeOnExec l.inherited).1.minCapacity := by
  let l := launch lim fs sys user
  obtain ⟨task, ht, _⟩ := build_task program input l choice tid none
  refine ⟨task, (closeOnExec l.inherited).1, ht, ?_, rfl, rfl⟩
  change ((∅ : Std.TreeMap Tid Task).insert tid _).get? tid = some task at ht
  simp [Std.TreeMap.get?_eq_getElem?] at ht
  subst task
  rfl

end

private theorem inheritance (gate : Prelude.Bytes.Chunked) (minor : Nat) (lim : ResourceLimits)
    (cpu : CpuUnlimited lim) (body sys user : List UInt8) :
    inheritedFailure (deployment lim (root gate minor body) sys user).inherited = none := by
  rw [inheritedFailure, List.findSome?_eq_none_iff]
  simp only [List.mem_cons, List.not_mem_nil, or_false, id, forall_eq_or_imp, forall_eq]
  refine ⟨rfl, ?_, ?_, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · change failsIf (!(root gate minor body).tree.pages.all (root gate minor body).backing.allocated) _ = none
    rw [Admitted.pages_allocated]
    rfl
  · have unique (i : Inherited) (h : i.fileSystem.pages.Nodup) :
        failsIf ((i.fileSystem.pages.foldl (·.insert ·) (∅ : Std.TreeSet Nat)).size !=
          i.fileSystem.pages.length) (.unsupported "a page backs two positions of inherited files") = none := by
      rw [count_unique _ h, bne_self_eq_false]
      rfl
    exact unique _ (Admitted.pages_unique gate minor body)
  · -- `limits` keeps PID 1's `RLIMIT_CPU`, which is unlimited (`CpuUnlimited`).
    have keep : (limits lim).get? RLIMIT_CPU = lim.get? RLIMIT_CPU := by
      simp only [limits, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert, RLIMIT_CPU,
        RLIMIT_STACK, RLIMIT_CORE, RLIMIT_NOFILE, RLIMIT_AS, RLIMIT_DATA]
      rfl
    change failsIf (((limits lim).limit RLIMIT_CPU).toOption.any (·.soft != RLIM_INFINITY)) _ = none
    unfold ResourceLimits.limit
    rw [keep]
    cases found : lim.get? RLIMIT_CPU with
    | none => rfl
    | some l =>
      change failsIf ((some l).any (·.soft != RLIM_INFINITY)) _ = none
      simp [cpu l found, failsIf]

/-! ## The engine file's page tail (`mainTailFailure`)

The loader compares the page cache past the end of `/engine` with what its mapping shows. The
deployed root holds the engine's bytes on fresh pages (`engine_page`), zero past its end, as the
reader's executable shows them. -/

private theorem search {m : FileMetadata} (c : Credentials) (acl : m.hasAcl = false)
    (mode : m.mode = 0o755) : checkSearchPermission m c = .permitted := by
  simp only [checkSearchPermission, checkPermission, acl, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  suffices permit : m.permissionBits c &&& AccessRequest.bits { execute := true } =
      AccessRequest.bits { execute := true } by
    simp [permittedByMode, permit]
  simp only [FileMetadata.permissionBits, mode]
  split <;> (first | rfl | split <;> rfl)

/-- `/engine` names a regular file listed by a searchable tmpfs root. -/
private theorem resolve_engine {fs : FileSystem} {dir : Directory} {rm m : FileMetadata} {f : FileId}
    (hr : fs.root? = some 0) (hd : fs.directories.get? 0 = some dir)
    (hm : fs.metadata.get? 0 = some rm) (kind : rm.kind = .directory)
    (type : rm.fileSystemType = some .tmpfs) (mode : rm.mode = 0o755)
    (encrypted : rm.encrypted = some false) (acl : rm.hasAcl = false)
    (fm : fs.metadata.get? f = some m) (regular : m.kind = .regular) (mount : m.mountPoint = false)
    (entry : dir.entries.get? "engine".toUTF8.toList = some (.known f)) (start : FileId) (c : Credentials) :
    fs.resolveFrom start c input.execfn .follow = .found f m := by
  have perm : checkSearchPermission rm c = .permitted := search c acl mode
  have good : input.execfn.isEmpty = false ∧ input.execfn.contains 0 = false ∧
      input.execfn.length + 1 ≤ Syscalls.Files.pathMax ∧
      (Path.parse input.execfn).absolute = true ∧
      (Path.parse input.execfn).components = ["engine".toUTF8.toList] ∧
      (Path.parse input.execfn).trailingSlash = false := by decide +kernel
  have ordinary : "engine".toUTF8.toList ≠ Path.dot ∧ "engine".toUTF8.toList ≠ Path.dotDot ∧
      "engine".toUTF8.toList.length ≤ nameMax := by decide +kernel
  simp only [FileSystem.resolveFrom, good.1, good.2.1, Nat.not_lt_of_ge good.2.2.1,
    good.2.2.2.1, good.2.2.2.2.1, good.2.2.2.2.2, Bool.false_eq_true, ↓reduceIte, hr]
  -- The resolver keeps its recursive walk and directory check private.
  run_tac Lean.Elab.Tactic.unfoldTarget (Lean.mkPrivateNameCore `LinuxUser.FileSystem.Resolve `LinuxUser.FileSystem.walk)
  run_tac Lean.Elab.Tactic.unfoldTarget (Lean.mkPrivateNameCore `LinuxUser.FileSystem.Resolve `LinuxUser.FileSystem.searchableDirectory)
  simp only [hd, hm, kind, type, FileSystemType.properties, encrypted, perm, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, ordinary.1, ordinary.2.1, Nat.not_lt_of_ge ordinary.2.2,
    List.isEmpty_nil, Bool.false_and, Bool.and_false,
    FinalComponentPolicy.checksProtectedRegular, entry, fm, mount, regular]

/-- The engine's last page, past `/engine`'s end, read through the file's page map. -/
private theorem tail_read (gate : Prelude.Bytes.Chunked) (minor : Nat) (lim : ResourceLimits)
    (body sys user : List UInt8) {o : Nat} (lo : 106496 ≤ o) (hi : o < 110592) :
    ({ pages := Std.TreeMap.filterMap
          (fun _ page => (deployment lim (root gate minor body) sys user).inherited.backing.pages.get? page)
          (pageMap (0 + BackingStore.pageCount gate.size) (BackingStore.pageCount Gate.engineElf.size)),
        nextPage := BackingStore.pageCount Gate.engineElf.size } : BackingStore).read 0 o =
      Gate.engineElf.getD o := by
  have count : 26 < BackingStore.pageCount Gate.engineElf.size := by decide +kernel
  have page : BackingStore.pageOf 0 o = 26 := by
    show (0 * 4096 + o) / 4096 = (26 : Nat); omega
  have stored : (Std.TreeMap.filterMap
      (fun _ page => (deployment lim (root gate minor body) sys user).inherited.backing.pages.get? page)
      (pageMap (0 + BackingStore.pageCount gate.size) (BackingStore.pageCount Gate.engineElf.size)))[26]? =
        some (filePage Gate.engineElf.getD 26) := by
    rw [Std.TreeMap.getElem?_filterMap', pageMap_get, ite_eq_left count, Option.bind_some,
      Std.TreeMap.get?_eq_getElem?]
    exact engine_page gate minor body count
  have idx : 26 * BackingStore.pageSize + (BackingStore.offsetOf 0 o).val = o := by
    show 26 * 4096 + (0 * 4096 + o) % 4096 = o; omega
  unfold BackingStore.read
  rw [page, stored]
  dsimp only
  rw [filePage_byte, idx]

/-- Past its end, the engine file's last page and the reader's mapping both show zeros. -/
private theorem tail_closed : (List.range (pageAlign Gate.engineElf.size - Gate.engineElf.size)).any
    (fun i => (if Gate.engineElf.size + i < pageAlign Gate.engineElf.size then
      Gate.engineElf.getD (Gate.engineElf.size + i) else 0) !=
        program.mappedByte (Gate.engineElf.size + i)) = false := by
  decide +kernel

private theorem main_tail (gate : Prelude.Bytes.Chunked) (minor : Nat) (lim : ResourceLimits)
    (body sys user : List UInt8) :
    mainTailFailure program input (deployment lim (root gate minor body) sys user) = none := by
  have resolved : (deployment lim (root gate minor body) sys user).inherited.fileSystem.resolve
      (deployment lim (root gate minor body) sys user).inherited.fsContext
      ((deployment lim (root gate minor body) sys user).inherited.callerCredentials.getD
        (deployment lim (root gate minor body) sys user).credentials) input.execfn .follow =
      .found 4 (Gate.metadata .regular 0o555) := by
    obtain ⟨dir, hd, entry⟩ : ∃ dir,
        (deployment lim (root gate minor body) sys user).inherited.fileSystem.directories.get? 0 =
          some dir ∧ dir.entries.get? "engine".toUTF8.toList = some (.known 4) :=
      ⟨_, rfl, by rfl'⟩
    exact resolve_engine rfl hd rfl rfl rfl rfl rfl rfl rfl rfl rfl entry _ _
  have contents : (deployment lim (root gate minor body) sys user).inherited.fileSystem.contents.get? 4 =
      some (.known Gate.engineElf.size
        (pageMap (0 + BackingStore.pageCount gate.size) (BackingStore.pageCount Gate.engineElf.size))) := rfl
  unfold mainTailFailure
  simp only [resolved, contents, Option.map_some]
  run_tac Lean.Elab.Tactic.unfoldTarget (Lean.mkPrivateNameCore `LinuxUser.Loader.Read `LinuxUser.Loader.regularFile)
  simp only [pure, Except.pure]
  run_tac Lean.Elab.Tactic.unfoldTarget (Lean.mkPrivateNameCore `LinuxUser.Loader.Read `LinuxUser.Loader.RegularFile.mappedByte)
  have size : Gate.engineElf.size = 107096 := by decide +kernel
  unfold failsIf
  rw [ite_eq_right_iff]
  intro failed
  simp only [Bool.and_eq_true, List.any_eq_true, List.mem_range] at failed
  obtain ⟨-, i, inside, differs⟩ := failed
  have bound : i < 3496 := by
    rw [size, show pageAlign 107096 - 107096 = 3496 by decide] at inside
    exact inside
  rw [tail_read gate minor lim body sys user (by omega) (by omega)] at differs
  have zeros := tail_closed
  rw [List.any_eq_false] at zeros
  exact absurd differs (zeros i (List.mem_range.mpr inside))

/-- The loader admits the deployed engine for every limit table, child, device minor,
checkpoint body and pair of prompts admitted by the frozen statement. -/
theorem launch_for_gate (gate : Prelude.Bytes.Chunked) : DeployLaunchOk gate Gate.engineElf := by
  intro lim minor body sys user tid complete cpu hb hs hu ht hmax _ _
  let fs := root gate minor body
  let l := deployment lim fs sys user
  let s := build P program input l choice tid none
  have loaded : load P program input l choice tid = .ok s :=
    load_of_checks (by omega) (by rw [static]; rfl)
      (accepted lim fs sys user complete (inheritance gate minor lim cpu body sys user))
      (main_tail gate minor lim body sys user)
  refine ⟨s, {
    loaded := ⟨program, choice, read_engine, possible, loaded⟩
    child := ⟨ht, hmax, rfl⟩
    ids := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    resourceLimits := rfl
    stack := stack_room lim fs sys user tid loaded
    distinct := by decide
    fds := by
      refine ⟨0, 1, ?_⟩
      change (closeOnExec reference.inherited).1.descriptors.toList = _
      decide +kernel
    descriptorView := descriptors_at lim fs sys user tid
    inputFd := by change keptFile? reference 0 = some (pipeFile 0 0); decide +kernel
    outputFd := by change keptFile? reference 1 = some (pipeFile 1 1); decide +kernel
    queues := ?_
    prompts := ⟨hs, hu⟩
    files := files gate minor body lim sys user program choice tid
    bodyOk := hb }⟩
  refine ⟨{buffers := [⟨0, stdin sys user⟩]}, {externalReaders := 1}, rfl, source_valid sys user hs hu, ?_,
    rfl, rfl, rfl, rfl, rfl⟩
  change stdin sys user ++ [] = stdin sys user
  exact List.append_nil _

theorem deployment_ok : DeployLaunchOk Gate.gateElf Gate.engineElf := launch_for_gate Gate.gateElf

end ProvableZdr.Llama2c.Deploy.Admitted
