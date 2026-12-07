import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SoloSite
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SoloSiteReturn
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SoloRobustRaw
import ProvableZdr.Gate.Contracts.Cleanup.OpenEvents
import ProvableZdr.Gate.Proof.Sub.KfFields.SpacesOwnedBase
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SoloGroupStages
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.FsContextExit
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SoloOpen
import ProvableZdr.Gate.Proof.Machine.ChildInstall
import LinuxUserProofs.VM.OpenFresh
import ProvableZdr.Gate.LinuxLemmas.TerminalFiles

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

namespace SoloSiteFiles

theorem noKvm {tid source k} (h : SoloSiteFiles tid source k) : VM.NoKvm k := by
  refine ⟨fun id f hit obj eq => ?_,h.vms⟩
  rcases h.files id f hit with ⟨p,target,_⟩ | ⟨⟨i,target⟩,_⟩ <;> rw [target] at eq <;> cases eq

theorem same {tid source} {k u : KernelData} (old : SoloSiteFiles tid source k)
    (tasks : u.tasks = k.tasks := by rfl) (tables : u.fileTables = k.fileTables := by rfl)
    (files : u.openFiles = k.openFiles := by rfl) (kvm : u.drivers.kvm = k.drivers.kvm := by rfl)
    (host : u.hostFacts = k.hostFacts := by rfl) : SoloSiteFiles tid source u := by
  refine ⟨fun id f hit => old.files id f (files ▸ hit),kvm ▸ old.vms,?_,fun t row live => ?_⟩
  · intro t row live fd small
    obtain ⟨tab,e,f,p,table,slot,got,target⟩ := old.stdio t (by simpa only [KernelData.task?,tasks] using row) live fd small
    exact ⟨tab,e,f,p,by simpa only [KernelData.fileTable?,tables] using table,slot,files ▸ got,target⟩
  · rw [host]; exact old.host t (by simpa only [KernelData.task?,tasks] using row) live

theorem memory {tid source k u} (old : SoloSiteFiles tid source k) (mem : Procs.MemoryFrame k u) :
    SoloSiteFiles tid source u := by cases mem; exact old.same

private theorem fillHoles_host (file : FileId) (l : List Nat) :
    ∀ k : KernelData, (k.fillHoles file l).hostFacts = k.hostFacts := by
  unfold KernelData.fillHoles
  induction l with
  | nil => intro _; rfl
  | cons idx rest ih =>
    intro s
    simp only [List.foldl_cons]
    cases s.fileSystem.contents.get? file with
    | none => exact ih s
    | some c => cases c with
      | unknown _ => exact ih s
      | known _ _ => dsimp only; split <;> exact ih _

/-- Syncing a file's mappings keeps the host facts. -/
theorem syncFile_host (k : KernelData) (file : FileId) : (k.syncFile file).hostFacts = k.hostFacts := by
  unfold KernelData.syncFile
  dsimp only
  generalize k.spaces.foldl (init := []) (fun indices _ space =>
    space.mappings.foldl (init := indices) fun indices _ mapping =>
      match mapping.kind.filePage? with
      | some page => if page.file == file then page.index :: indices else indices
      | none => indices) = l
  split
  · rfl
  · have kept := fillHoles_host file l k
    generalize k.fillHoles file l = mid at kept ⊢
    split <;> exact kept

theorem sync {tid source k} (old : SoloSiteFiles tid source k) (id : FileId) : SoloSiteFiles tid source (k.syncFile id) := by
  have data_ := BssStep.syncFile_meta k id
  exact old.same data_.1 (Handlers.syncFile k id).tables data_.2.2.1 data_.2.2.2.2.1 (syncFile_host k id)

theorem offset {tid source k id f} (old : SoloSiteFiles tid source k)
    (hit : k.openFiles.openFiles.get? id = some f) (n : Nat) : SoloSiteFiles tid source (k.setOpenFileOffset id f n) := by
  refine ⟨?_,old.vms,?_,fun t row live => old.host t row live⟩
  · intro j g got
    change (k.openFiles.openFiles.insert id {f with offset := n})[j]? = some g at got
    rw [Std.TreeMap.getElem?_insert] at got
    split at got
    · cases got; exact (old.files id f hit : SiteFileRow source f)
    · exact old.files _ _ got
  · intro t row live fd small
    obtain ⟨tab,e,g,p,table,slot,file,target⟩ := old.stdio t row live fd small
    by_cases eq : id = e.openFileId
    · subst id
      cases Option.some.inj (hit.symm.trans file)
      exact ⟨tab,e,{f with offset := n},p,table,slot,by
        change (k.openFiles.openFiles.insert e.openFileId {f with offset := n})[e.openFileId]? = _
        simp,target⟩
    · exact ⟨tab,e,g,p,table,slot,by
        change (k.openFiles.openFiles.insert id {f with offset := n})[e.openFileId]? = _
        simpa only [Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_insert,Std.LawfulEqCmp.compare_eq_iff_eq,eq,ite_false] using file,target⟩

end SoloSiteFiles

theorem soloBasicFileFrames {tid source k nr raw answers cpu r} (h : SoloSiteFiles tid source k)
    (number : nr = 8 ∨ nr = 9 ∨ nr = 10 ∨ nr = 11 ∨ nr = 12 ∨ nr = 218)
    (ran : Syscalls.execute k nr raw answers cpu = .ok r) : SoloSiteFiles tid source r.kernel := by
  rcases number with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Walk.returning_noKvm (f := fun a => Syscalls.Files.Lseek.execute (.decode a)) h SoloSiteFiles.noKvm rfl
      (Procs.Seek.body_preserves (fun old hit n => old.offset hit n) _) ran
  · exact Walk.returning_noKvm (f := fun a => Memory.Mmap.execute (.decode a)) h SoloSiteFiles.noKvm rfl
      (Procs.MmapCall.body_preserves SoloSiteFiles.memory SoloSiteFiles.sync _) ran
  · exact Walk.returning_noKvm (f := fun a => Memory.Mprotect.execute (.decode a)) h SoloSiteFiles.noKvm rfl
      (Procs.protect_body_preserves SoloSiteFiles.memory _) ran
  · exact Walk.returning_noKvm (f := fun a => Memory.Munmap.execute (.decode a)) h SoloSiteFiles.noKvm rfl
      (Procs.unmap_body_preserves SoloSiteFiles.memory _) ran
  · exact Walk.returning_noKvm (f := fun a => Memory.Brk.execute (.decode a)) h SoloSiteFiles.noKvm rfl
      (Procs.break_body_preserves SoloSiteFiles.memory _) ran
  · apply Walk.returning_noKvm (f := fun a => SetTidAddress.execute a.arg1) h SoloSiteFiles.noKvm rfl _ ran
    apply Procs.tid_address_preserves
    intro ctx last v before edit
    obtain ⟨_,t,_,row,eq⟩ := run_modifyCurrentTask edit
    exact eq ▸ before.set row _ rfl (fun x => x)

/-! ## The other allowed numbers

ioctl (16) and arch_prctl (158) keep the descriptors; close (3), open (2) and exit_group (231)
edit them. read, write, readv and writev (0, 1, 19, 20) are `soloIOFileFrames`
(`SoloFramesIO.lean`), taken here as the named input `SoloIOFiles`. -/

namespace SoloSiteFiles

/-- Every descriptor names a pipe or a regular file. -/
theorem fileRows {tid source k} (h : SoloSiteFiles tid source k) : SoloFileRows tid k := by
  intro _ _ _ _ _ _ _ _ hit
  rcases h.files _ _ hit with ⟨p,target,_⟩ | ⟨⟨i,target⟩,_⟩
  · exact .inl ⟨p,target⟩
  · exact .inr ⟨i,target⟩

theorem grows {tid source k u} (h : SoloSiteFiles tid source k) (growth : KernelFrame.Grows k u) :
    SoloSiteFiles tid source u :=
  h.memory (Sub.KfFields.Spaces.grows_memory growth)

end SoloSiteFiles

set_option maxHeartbeats 600000 in
/-- An ioctl on a pipe or a regular file returns a scalar and leaves the kernel unchanged. -/
theorem soloIoctlFiles {tid source k raw answers cpu r} (h : SoloSiteFiles tid source k)
    (cur : k.current = some tid) (ran : Syscalls.execute k 16 raw answers cpu = .ok r) :
    SoloSiteFiles tid source r.kernel := by
  apply Walk.dispatch_noKvm (handler := fun raw => growingStacks (Ioctl.execute (.decode raw)))
    SoloSiteFiles.noKvm rfl _ ran
  intro last out body
  apply KernelFrame.stack_retries (Q := fun _ u => SoloSiteFiles tid source u) _ body
  intro c final value growth inner
  have base := h.grows growth
  obtain ⟨same,_⟩ := Copies.soloIoctlBody _ (growth.quiet.current.trans cur) base.fileRows inner
  exact same ▸ base

set_option maxHeartbeats 800000 in
/-- ARCH_SET_FS changes only the caller's saved user entry, or returns EPERM. -/
theorem soloArchFiles {tid source k raw answers cpu r} (h : SoloSiteFiles tid source k)
    (call : KernelData.PendingSyscall k tid) (option : raw.arg1.setWidth 32 = ArchPrctl.ARCH_SET_FS)
    (ran : Syscalls.execute k 158 raw answers cpu = .ok r) : SoloSiteFiles tid source r.kernel := by
  obtain ⟨cur,row,phase⟩ := pendingSyscall_lookup call
  apply Walk.dispatch_noKvm
    (handler := Handler.returning fun a => growingStacks (ArchPrctl.execute (a.arg1.setWidth 32) a.arg2))
    SoloSiteFiles.noKvm rfl _ ran
  intro last out body
  unfold Handler.returning at body
  rw [StateT.run_map] at body
  dsimp only at body
  rw [option] at body
  by_cases bound : raw.arg2.toNat < Memory.Range.taskSize
  · have exactRun := VM.archPrctl_setFS_run (cpu := cpu) (growths := some []) k tid call.task call.entry
      raw.arg2 answers cur row phase bound
    rw [VM.growingStacks_run_ok _ _ _ _ exactRun] at body
    cases body
    exact h.set row _ rfl (fun _ => by simp [Task.exitWork,phase])
  · have scalar : (ArchPrctl.execute ArchPrctl.ARCH_SET_FS raw.arg2).run
        ⟨k,answers,[],some [],cpu⟩ = .ok (Errno.EPERM.result,⟨k,answers,[],some [],cpu⟩) := by
      simp [ArchPrctl.execute,ArchPrctl.ARCH_SET_FS,ArchPrctl.ARCH_GET_CPUID,ArchPrctl.ARCH_SET_CPUID,
        ArchPrctl.ARCH_GET_XCOMP_SUPP,ArchPrctl.ARCH_GET_XCOMP_PERM,ArchPrctl.ARCH_GET_XCOMP_GUEST_PERM,
        ArchPrctl.ARCH_REQ_XCOMP_PERM,ArchPrctl.ARCH_REQ_XCOMP_GUEST_PERM,Nat.le_of_not_gt bound]
      <;> rfl
    rw [VM.growingStacks_run_ok _ _ _ _ scalar] at body
    cases body
    exact h

namespace SoloSiteFiles

/-- A description that keeps its status and its pipe or file target keeps its row. -/
theorem kept {source} {before after : OpenFile} (row : SiteFileRow source before)
    (status : after.status = before.status) (target : TargetKept before.target after.target) :
    SiteFileRow source after := by
  have plain : PlainTarget before.target := by
    rcases row with ⟨p,eq,_⟩ | ⟨⟨i,eq⟩,_⟩ <;> rw [eq] <;> exact ⟨nofun,nofun,nofun⟩
  have same := target.eq plain
  have write : OpenFile.Writable after → OpenFile.Writable before := by
    unfold OpenFile.Writable OpenFile.hasFlag
    rw [status]
    exact id
  rcases row with ⟨p,eq,ro⟩ | ⟨⟨i,eq⟩,closed⟩
  · exact .inl ⟨p,same.trans eq,fun src w => ro src (write w)⟩
  · refine .inr ⟨⟨i,same.trans eq⟩,?_⟩
    have shut : ¬ OpenFile.Writable before := fun w => by
      unfold OpenFile.writable? at closed
      rw [dite_eq_left w] at closed
      cases closed
    unfold OpenFile.writable?
    exact dite_eq_right fun w => shut (write w)

open scoped LinuxUserProofs.VM.FileTableOrder in
/-- Erasing a descriptor numbered 3 or more keeps the descriptions and descriptors 0 to 2. -/
theorem eraseHigh {tid source k} (h : SoloSiteFiles tid source k) (table : FileTableId) {n : Nat}
    (high : 3 ≤ n) : SoloSiteFiles tid source (k.modifyFileTable table (·.erase n)) := by
  refine ⟨h.files,h.vms,?_,fun t row live => h.host t row live⟩
  intro t row live fd small
  obtain ⟨tab,e,f,p,hit,slot,got,target⟩ := h.stdio t row live fd small
  simp only [KernelData.fileTable?,Std.TreeMap.get?_eq_getElem?] at hit
  by_cases same : table = t.fileTable
  · subst same
    refine ⟨tab.erase n,e,f,p,?_,?_,got,target⟩
    · simp only [KernelData.fileTable?,KernelData.modifyFileTable,Std.TreeMap.get?_eq_getElem?]
      rw [Std.TreeMap.getElem?_modify,hit]
      simp [Std.ReflCmp.compare_self]
    · have ne : compare n fd ≠ .eq := fun eq => by
        have := Std.LawfulEqCmp.eq_of_compare eq
        omega
      simpa only [FileTable.erase,Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_erase,ne,↓reduceIte] using slot
  · refine ⟨tab,e,f,p,?_,slot,got,target⟩
    simp only [KernelData.fileTable?,KernelData.modifyFileTable,Std.TreeMap.get?_eq_getElem?]
    rw [Std.TreeMap.getElem?_modify,hit]
    have ne : compare table t.fileTable ≠ .eq := fun eq => same (Std.LawfulEqCmp.eq_of_compare eq)
    simp [ne]

/-- Copy of `KernelFrame.EntriesKept.released_present` (private there): a released
description's sweep leaves every other description present. -/
private theorem released_present {k : KernelData} {id closing : OpenFileId}
    (noKvm : VM.NoKvm k) (ne : closing ≠ id) (was : (k.openFiles.openFiles.get? id).isSome = true) :
    ((VM.releasedFileResources k closing).openFiles.openFiles.get? id).isSome = true := by
  have erased : ((k.openFiles.erase closing).openFiles.get? id).isSome = true := by
    unfold OpenFileTable.erase
    rw [KernelFrame.EntriesKept.mapEpolls]
    have cmp : compare closing id ≠ .eq := fun eq => ne (Std.LawfulEqCmp.eq_of_compare eq)
    simpa only [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_erase, cmp, ↓reduceIte] using was
  unfold VM.releasedFileResources
  rw [VM.releaseDriver_noKvm noKvm]
  have drop (m : KernelData) : m.dropUnopenedPipes.openFiles = m.openFiles := rfl
  rw [drop]
  repeat' split
  all_goals first
    | exact erased
    | exact (KernelFrame.EntriesKept.mapEpolls _ _ _).trans ((KernelFrame.EntriesKept.mapEpolls _ _ _).trans erased)

/-- A checked release keeps the rows: no description is a socket, and a description some
descriptor still names, such as one of descriptors 0 to 2, is held and stays. -/
theorem release {tid source k u closing es} (h : SoloSiteFiles tid source k)
    (ran : k.releaseOpenFileCheckedE closing = .ok (u, es)) : SoloSiteFiles tid source u := by
  have plain : ∀ f, k.openFiles.openFiles.get? closing = some f → ∀ n, f.target ≠ .socket n := by
    intro f hit n eq
    rcases h.files _ _ hit with ⟨p,t,_⟩ | ⟨⟨i,t⟩,_⟩ <;> rw [t] at eq <;> cases eq
  have quiet := Resume.releasePlain plain ran
  have files : ∀ id f, u.openFiles.openFiles.get? id = some f → SiteFileRow source f := by
    intro id f hit
    obtain ⟨before,was,status,target⟩ := quiet.files.opened id f hit
    exact kept (h.files _ _ was) status target
  obtain ⟨-, hu, -⟩ := KernelData.releaseOpenFileCheckedE_ok ran
  rw [KernelData.releaseOpenFile_eq] at hu
  split at hu
  · subst hu; exact h
  rename_i unheld
  split at hu
  · rename_i n found
    obtain ⟨f,got,target⟩ := Option.map_eq_some_iff.mp found
    have tag : f.target = .socket n := by
      revert target; cases f.target <;> intro h <;> first | (cases h; done) | (cases h; rfl)
    exact (plain f got n tag).elim
  all_goals
    subst hu
    have free := VM.releasedFileResources_kept h.noKvm closing
    refine ⟨files,free.noKvm.vms,?_,fun t row live => by
      rw [quiet.host]; exact h.host t (by simpa only [KernelData.task?,quiet.tasks] using row) live⟩
    intro t row live fd small
    have back : k.task? tid = some t := by simpa only [KernelData.task?,quiet.tasks] using row
    obtain ⟨tab,e,f,p,hit,slot,got,target⟩ := h.stdio t back live fd small
    have held := TwoProcessFrame.held_of_descriptor k hit slot
    have present := released_present h.noKvm (closing := closing) (id := e.openFileId)
      (fun eq => unheld (eq ▸ held)) (Option.isSome_of_eq_some got)
    obtain ⟨g,now⟩ := Option.isSome_iff_exists.mp present
    obtain ⟨before,was,_,kept⟩ := quiet.files.opened _ g now
    cases Option.some.inj (got.symm.trans was)
    have plainF : PlainTarget f.target := by rw [target]; exact ⟨nofun,nofun,nofun⟩
    exact ⟨tab,e,g,p,by simpa only [KernelData.fileTable?,quiet.tables] using hit,slot,now,
      (kept.eq plainF).trans target⟩

end SoloSiteFiles

open LinuxUser.Syscalls.Files in
/-- Close of a descriptor numbered 3 or more: the erase misses descriptors 0 to 2 and the
release keeps every row. -/
theorem soloCloseBodyFiles {tid source} (args : Close.Arguments) (high : 3 ≤ args.descriptor.toNat) :
    Files.WriteActions.KernelKeeps (SoloSiteFiles tid source) (Close.execute args) := by
  intro ctx last val h actual
  rw [Close.execute_eq] at actual; unfold Close.executeE at actual
  have rest := Transfers.run_get_bind actual
  dsimp only at rest
  obtain ⟨tab,c1,tableRan,afterTable⟩ := run_bind_ok rest
  obtain ⟨e1,tableAt⟩ := Transfers.run_getFileTable tableRan
  subst c1
  obtain ⟨fd,c2,look,afterFd⟩ := run_bind_ok afterTable
  have kept := Walk.Reads.descriptor _ _ _ look
  cases fd with
  | none => cases afterFd; exact kept ▸ h
  | some d =>
    have num : d.descriptor = args.descriptor.toNat := by
      unfold descriptorContext? at look
      split at look
      · simp [pure,StateT.pure,StateT.run,Except.pure] at look
      · split at look
        · simp [pure,StateT.pure,StateT.run,Except.pure] at look
        · simp [pure,StateT.pure,StateT.run,Except.pure] at look
          rw [← look.1]
    obtain ⟨t,c3,taskRan,afterCaller⟩ := run_bind_ok afterFd
    obtain ⟨e3,caller⟩ := run_getCurrentTask taskRan
    subst c3
    split at afterCaller <;> try contradiction
    obtain ⟨choice,c4,_,tail⟩ := run_bind_ok afterCaller
    cases choice
    cases effect : Close.effectE ctx.kernel t d .complete with
    | error err =>
      simp [liftM,monadLift,MonadLift.monadLift,StateT.lift,bind,StateT.bind,StateT.run,Except.bind,effect] at tail
    | ok pair =>
      obtain ⟨eff,events⟩ := pair
      obtain ⟨next,rfl,release⟩ := Copies.close_effect_release effect
      have finish := (h.eraseHigh t.fileTable (num ▸ high)).release release
      simp [liftM,monadLift,MonadLift.monadLift,StateT.lift,bind,StateT.bind,StateT.run,Except.bind,effect,
        applyEffect,setKernel,modify,modifyGet,MonadStateOf.modifyGet,StateT.modifyGet,pure,StateT.pure,Except.pure] at tail
      obtain ⟨_,rfl⟩ := tail
      exact finish

/-- close of fd 3 or 4 removes that descriptor and possibly its description; descriptors 0 to 2
and the other descriptions stay. -/
theorem soloCloseFiles {tid source k raw answers cpu r} (h : SoloSiteFiles tid source k)
    (fd : Llama2c.fdIn raw.arg1 [3,4] = true)
    (ran : Syscalls.execute k 3 raw answers cpu = .ok r) : SoloSiteFiles tid source r.kernel := by
  have high : 3 ≤ (Files.Close.Arguments.decode raw).descriptor.toNat := by
    simp only [Llama2c.fdIn,List.any_cons,List.any_nil,Bool.or_false,Bool.or_eq_true,beq_iff_eq] at fd
    show 3 ≤ (raw.arg1.setWidth 32).toNat
    rcases fd with eq | eq <;> rw [eq] <;> decide
  exact Walk.returning_noKvm (f := fun a => Files.Close.execute (.decode a)) h SoloSiteFiles.noKvm rfl
    (soloCloseBodyFiles _ high) ran

section Open
open LinuxUser.Syscalls.Files

/-- What `open` leaves before its completion: the rows of `SoloSiteFiles`, but a description may
also be a driver's, when a descriptor of `tid` names it. -/
structure SoloOpenRows (tid : Tid) (source : PipeId) (k : KernelData) : Prop where
  files : ∀ id f, k.openFiles.openFiles.get? id = some f → SiteFileRow source f ∨
    ((∃ d, f.target = .driver d) ∧ ∃ t table fd e, k.task? tid = some t ∧
      k.fileTable? t.fileTable = some table ∧ table.descriptors.get? fd = some e ∧ e.openFileId = id)
  vms : k.drivers.kvm.vms.toList = []
  stdio : ∀ t, k.task? tid = some t → t.exitWork = none → ∀ fd < 3, PipeSlot k t fd
  host : ∀ t, k.task? tid = some t → t.exitWork = none → k.hostFacts.fileIdentitiesMapped = .known true

namespace SoloOpenRows

/-- A driver description that a descriptor names is held, so no KVM object is unreferenced. -/
theorem referenced {tid source k} (h : SoloOpenRows tid source k) : k.allKvmReferenced = true := by
  unfold KernelData.allKvmReferenced
  rw [h.vms]
  simp only [List.all_nil, Bool.and_true, List.all_eq_true]
  intro p hp
  have hget : k.openFiles.openFiles.get? p.1 = some p.2 := by
    rw [Std.TreeMap.get?_eq_getElem?]
    exact Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hp
  rcases h.files p.1 p.2 hget with (⟨q,target,_⟩ | ⟨⟨i,target⟩,_⟩) | ⟨_,t,table,fd,e,_,tab,slot,named⟩
  · rw [target]; rfl
  · rw [target]; rfl
  · have held := TwoProcessFrame.held_of_descriptor k tab slot
    rw [named] at held
    split <;> simp [held]

end SoloOpenRows

theorem SoloSiteFiles.loose {tid source k} (h : SoloSiteFiles tid source k) : SoloOpenRows tid source k :=
  ⟨fun id f got => .inl (h.files id f got),h.vms,h.stdio,h.host⟩

theorem SoloSiteFiles.truncateContents {tid source k} (h : SoloSiteFiles tid source k) (file : FileId) (size : Nat) :
    SoloSiteFiles tid source (k.truncateFileContents file size) := by
  unfold KernelData.truncateFileContents
  split
  · exact h
  · exact SoloSiteFiles.sync h.same file

theorem SoloSiteFiles.truncate {tid source k} (h : SoloSiteFiles tid source k) (file : FileId) (size : Nat)
    (credentials : Credentials) : SoloSiteFiles tid source (k.truncateFile file size credentials) := by
  unfold KernelData.truncateFile
  split
  · exact h
  · exact (h.truncateContents file size).same

/-- The driver sweep after a returning handler keeps a kernel whose KVM objects are all referenced. -/
theorem dispatch_referenced {R : KernelData → Prop} {k : KernelData} {nr raw answers cpu result handler}
    (free : ∀ {v}, R v → v.allKvmReferenced = true) (catalogAt : catalog.lookup nr = some handler)
    (body : ∀ {last out}, (handler raw).run {kernel := k, answers, cpu} = .ok (out, last) →
      R last.kernel)
    (ran : Syscalls.execute k nr raw answers cpu = .ok result) : R result.kernel := by
  unfold Syscalls.execute at ran
  rw [catalogAt] at ran
  obtain ⟨last, wrapped, finished⟩ := Walk.runOutcome_ok ran
  rw [finished]
  unfold withDriverReleaseOnReturn at wrapped
  obtain ⟨out, mid, act, tail⟩ := ProvableZdr.Gate.Proof.run_bind_ok wrapped
  have keep := body act
  dsimp only at tail
  split at tail
  · obtain ⟨t, c1, lookup, tail⟩ := ProvableZdr.Gate.Proof.run_bind_ok tail
    rw [(ProvableZdr.Gate.Proof.run_getCurrentTask lookup).1] at tail
    obtain ⟨_, c2, sweep, tail⟩ := ProvableZdr.Gate.Proof.run_bind_ok tail
    change Kvm.releaseUnheld _ mid = .ok (_, _) at sweep
    rw [VM.releaseUnheld_run_of_allKvmReferenced _ _ (free keep)] at sweep
    obtain ⟨rfl, same⟩ := Prod.mk.inj (Except.ok.inj sweep)
    rw [← same] at tail
    exact (Prod.mk.inj (Except.ok.inj tail)).2 ▸ keep
  · exact (Prod.mk.inj (Except.ok.inj tail)).2 ▸ keep

/-- Installing a description at a free descriptor of a table keeps every other slot and row. -/
private theorem soloInstall {tid source} {k : KernelData} {tab : FileTableId} {table : FileTable} {fd : Nat}
    {f : OpenFile} {coe : Bool} (h : SoloSiteFiles tid source k)
    (atTab : k.fileTable? tab = some table) (free : table.descriptors.get? fd = none)
    (row : SiteFileRow source f ∨ ((∃ d, f.target = .driver d) ∧ ∃ t, k.task? tid = some t ∧ t.fileTable = tab)) :
    SoloOpenRows tid source (k.installOpenFile tab fd f coe) := by
  let entry : DescriptorEntry := ⟨k.freshOpenFile,coe⟩
  have tables (id : FileTableId) : (k.installOpenFile tab fd f coe).fileTable? id =
      (k.modifyFileTable tab (·.insert fd entry)).fileTable? id := rfl
  refine ⟨?_,h.vms,?_,fun t row live => h.host t row live⟩
  · intro id g got
    change (k.openFiles.openFiles.insert k.freshOpenFile f)[id]? = some g at got
    rw [Std.TreeMap.getElem?_insert] at got
    split at got
    · rename_i hit
      cases got
      rcases row with row | ⟨driver,t,trow,ttab⟩
      · exact .inl row
      · refine .inr ⟨driver,t,table.insert fd entry,fd,entry,trow,?_,?_,Std.LawfulEqCmp.eq_of_compare hit⟩
        · rw [tables,fileTable?_modifyFileTable,ite_eq_left ttab,atTab]; rfl
        · rw [descriptors_insert,ite_eq_left rfl]
    · exact .inl (h.files id g got)
  · intro t trow live n small
    obtain ⟨tb,e,g,p,tabEq,slot,file,target⟩ := h.stdio t trow live n small
    have ne : e.openFileId ≠ k.freshOpenFile := VM.descriptor_ne_freshOpenFile tabEq slot
    have opened : (k.installOpenFile tab fd f coe).openFiles.openFiles.get? e.openFileId = some g := by
      change (k.openFiles.openFiles.insert k.freshOpenFile f)[e.openFileId]? = some g
      rw [Std.TreeMap.getElem?_insert,ite_eq_right (fun eq => ne (Std.LawfulEqCmp.eq_of_compare eq).symm)]
      exact file
    by_cases same : t.fileTable = tab
    · rw [same,atTab] at tabEq
      cases tabEq
      refine ⟨table.insert fd entry,e,g,p,?_,?_,opened,target⟩
      · rw [tables,fileTable?_modifyFileTable,ite_eq_left same,atTab]; rfl
      · rw [descriptors_insert,ite_eq_right]
        · exact slot
        · intro eq; rw [eq,free] at slot; cases slot
    · refine ⟨tb,e,g,p,?_,slot,opened,target⟩
      rw [tables,fileTable?_modifyFileTable,ite_eq_right same]; exact tabEq

/-- A description whose access mode is read-only is not writable. -/
private theorem closedOfMode {f : OpenFile} (mode : f.status.toNat % 4 = 0) : f.writable? = none := by
  unfold OpenFile.writable?
  exact dite_eq_right fun w => by
    unfold OpenFile.Writable at w
    obtain ⟨_,w⟩ := w
    omega

/-- `argsOk`'s `open` flags give a read-only access mode. -/
private theorem openModeRO {raw : RawArguments} (flags : raw.arg2 = Llama2c.openFlagsRO) :
    (Open.openStatus (Open.Arguments.decode raw).toRequest.flags).toNat % 4 = 0 := by
  rw [show (Open.Arguments.decode raw).toRequest.flags = (Open.Arguments.mk 0 Llama2c.openFlagsRO 0).toRequest.flags by
    simp only [Open.Arguments.decode,Open.Arguments.toRequest,Open.Request.build,flags]]
  decide +kernel

/-- The effect of `open` on `SoloSiteFiles`: a failure is quiet; a success installs a regular
file opened read-only, or a driver's description, at the lowest free descriptor of the caller's
table. -/
private theorem soloOpenEffect {tid source} {ctx mid : Context} {rs : Open.Resources} {req : Open.Request}
    (h : SoloSiteFiles tid source ctx.kernel) (cur : ctx.kernel.current = some tid)
    (mode : (Open.openStatus req.flags).toNat % 4 = 0)
    (read : Open.Resources.read.run ctx = .ok (rs,mid)) (choice : Open.Choice ctx.kernel rs req) :
    SoloOpenRows tid source (Open.effect ctx.kernel rs req choice).kernel ∧
      (Open.effect ctx.kernel rs req choice).kernel.tasks = ctx.kernel.tasks := by
  obtain ⟨_,t,task,_,tableId,_,curTable,_⟩ := ProvableZdr.Gate.Proof.Files.open_resources_of_ok read
  have trow : ctx.kernel.task? tid = some t := by
    simpa only [KernelData.currentTask?,cur,Option.bind_some] using task
  have atTab : ctx.kernel.fileTable? rs.fileTableId = some rs.fileTable := by
    simpa only [KernelData.currentFileTable?,task,Option.bind_some,← tableId] using curTable
  have free (r : DescriptorReservation rs.fileTable rs.descriptorLimit 0) :
      rs.fileTable.descriptors.get? r.descriptor = none := by
    have low := r.lowest
    unfold FileTable.LowestFree FileTable.lowestFree at low
    -- lean-x86: `lowestFree` tests `(get? d).isNone` inline (no `occupied`).
    try unfold FileTable.occupied at low
    cases hd : rs.fileTable.descriptors.get? r.descriptor with
    | none => rfl
    | some _ =>
      simp only [hd,Option.isSome_some,Option.isNone_some,Bool.true_or,Bool.not_true,Bool.and_false,
        Bool.false_and,Bool.false_eq_true] at low
  cases choice with
  | openedExisting reservation _ _ file md _ _ target next got =>
    obtain ⟨rfl,kind⟩ := Opens.opened_source got
    have row : SiteFileRow source {target := target, offset := 0, status := Open.openStatus req.flags} ∨
        ((∃ d, target = .driver d) ∧ ∃ t, ctx.kernel.task? tid = some t ∧ t.fileTable = rs.fileTableId) := by
      rcases kind with eq | driver
      · exact .inl (.inr ⟨⟨file,eq⟩,closedOfMode mode⟩)
      · exact .inr ⟨driver,t,trow,tableId.symm⟩
    simp only [Open.effect]
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Files.Open `LinuxUser.Syscalls.Files.Open.truncateOnOpen))))
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Files.Open `LinuxUser.Syscalls.Files.Open.installOpen))))
    split
    · have q := Opens.Quiet.truncate ctx.kernel file 0 rs.credentials
      have rowQ : ∀ id, (ctx.kernel.truncateFile file 0 rs.credentials).task? id = ctx.kernel.task? id := by
        intro id; simp only [KernelData.task?,q.tasks]
      refine ⟨soloInstall (h.truncate file 0 rs.credentials)
        (by simpa only [KernelData.fileTable?,q.tables] using atTab) (free reservation) ?_,q.tasks⟩
      rcases row with row | ⟨driver,t',r',eq⟩
      · exact .inl row
      · exact .inr ⟨driver,t',(rowQ tid).trans r',eq⟩
    · exact ⟨soloInstall h atTab (free reservation) row,rfl⟩
  | created reservation _ _ parent name parentMetadata _ inode _ =>
    simp only [Open.effect]
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Files.Open `LinuxUser.Syscalls.Files.Open.create))))
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Files.Open `LinuxUser.Syscalls.Files.Open.installOpen))))
    exact ⟨soloInstall h.same atTab (free reservation) (.inl (.inr ⟨⟨_,rfl⟩,closedOfMode mode⟩)),rfl⟩
  | failed err why =>
    simp only [Open.effect]
    cases why <;> first
      | exact ⟨h.loose,rfl⟩
      | exact ⟨h.same.loose,rfl⟩
      | skip
    rename_i state
    cases state
    · exact ⟨h.loose,rfl⟩
    · exact ⟨(h.truncateContents _ 0).loose,(Opens.Quiet.truncateContents ctx.kernel _ 0).tasks⟩

/-- The raw `open`: the loose rows, and the task table unchanged. -/
theorem soloOpenRaw {tid source k raw answers cpu r} (h : SoloSiteFiles tid source k)
    (cur : k.current = some tid) (flags : raw.arg2 = Llama2c.openFlagsRO)
    (ran : Syscalls.execute k 2 raw answers cpu = .ok r) :
    SoloOpenRows tid source r.kernel ∧ r.kernel.tasks = k.tasks := by
  apply dispatch_referenced (R := fun v => SoloOpenRows tid source v ∧ v.tasks = k.tasks)
    (handler := Handler.returning fun raw => growingStacks (Open.execute (Open.Arguments.decode raw)))
    (fun held => held.1.referenced) rfl _ ran
  intro last out body
  obtain ⟨_,inner,_⟩ := Walk.returning_run body
  apply KernelFrame.stack_retries (Q := fun _ u => SoloOpenRows tid source u ∧ u.tasks = k.tasks) _ inner
  intro c l v grows actual
  obtain ⟨rs,choice,⟨mid,read⟩,eq,_⟩ := ProvableZdr.Gate.Proof.Files.open_run_effect actual
  have q := grows.quiet
  obtain ⟨rows,tasks⟩ := soloOpenEffect (h.grows grows) (q.current.trans cur) (openModeRO flags) read choice
  exact eq ▸ ⟨rows,tasks.trans q.tasks⟩

/-- A returning call whose caller has no pending signal and no rseq refresh completes by putting
the caller back in user mode, and changes nothing else in the kernel. -/
theorem completeCalm {s u : KernelState} {tid es} {r : Syscalls.Result} {value}
    (returned : r.outcome = .returns value)
    (calm : ∀ t, r.kernel.task? tid = some t → t.exitWork = none → t.signalPending = false ∧ t.rseqNotify = false)
    (step : Engine.completeSyscall P s tid r = .next u es) :
    ∃ c : KernelData.PendingSyscall r.kernel tid, u.external = r.kernel.setTask tid {c.task with phase := .user} := by
  simp only [Engine.completeSyscall,Rseq.guardTransition,returned] at step
  split at step <;> try contradiction
  split at step
  · have gaps : ∀ (c : Prop) [Decidable c] (a b),
        (if c then Step.Result.gap a else Step.Result.gap b) ≠ Step.Result.next u es := by
      intro c _ a b
      split <;> nofun
    exact (gaps _ _ _ step).elim
  cases caller : r.kernel.pendingSyscall? tid with
  | none => simp only [caller] at step; contradiction
  | some c =>
    simp only [caller] at step
    refine ⟨c,?_⟩
    have row : r.kernel.task? tid = some c.task := TaskAt.lookup c.toTaskAt
    have live : c.task.exitWork = none := by
      have pend := c.pending
      unfold Task.exitWork
      split
      · rename_i w hw
        change c.task.phase.syscallEntry?.isSome = true at pend
        rw [hw] at pend
        cases pend
      · rfl
    obtain ⟨sig,rseq⟩ := calm c.task row live
    have sig' : ({c.task with phase := .user} : Task).signalPending = false := sig
    have back : (r.kernel.setTask tid {c.task with phase := .user}).task? tid =
        some {c.task with phase := .user} := by
      rw [task?_setTask,ite_eq_left rfl]
    unfold Engine.deliverSignals at step
    simp only [Engine.resumeSyscall,back,sig',Bool.false_eq_true,ite_false] at step
    rw [ProvableZdr.Gate.Proof.Files.finish_signal_eq] at step
    simp only [Rseq.onUserReturn,Rseq.refreshIfNotified,back,Option.any_some] at step
    simp only [rseq,Bool.and_false,Bool.false_eq_true,ite_false,Step.Result.next.injEq] at step
    rw [← step.1]
    simp only [rseq]

/-- After a returning call completes with its caller calm, every descriptor of `tid` in the raw
kernel still names its description at `u`, so `Safe` at `u` bounds it: the input pipe at 0, the
output pipe at 1 or 2, or a read-only model or tokenizer file. In particular, the descriptor a
successful solo `open` installs targets `.file` at `u`. -/
theorem opened_fd_file_after {loaded tid ports pre s ans u es} {r : Syscalls.Result} {value}
    (safe : Llama2c.PrefixSafe loaded tid ports) (hist : AdmittedEdges loaded pre s)
    (before : ∀ e ∈ pre, Ladder.exitStatus? e.events = none)
    (returned : r.outcome = .returns value)
    (calm : ∀ t, r.kernel.task? tid = some t → t.exitWork = none → t.signalPending = false ∧ t.rseqNotify = false)
    (done_ : Engine.completeSyscall P s tid r = .next u es) (step : Engine.step P s (.reply ans) = .next u es)
    {t table fd e f} (row : r.kernel.task? tid = some t) (tab : r.kernel.fileTable? t.fileTable = some table)
    (slot : table.descriptors.get? fd = some e) (file : r.kernel.openFiles.openFiles.get? e.openFileId = some f) :
    (fd = 0 ∧ f.target = .pipe ports.source) ∨ ((fd = 1 ∨ fd = 2) ∧ f.target = .pipe ports.sink) ∨
      ((f.target = .file ports.model ∨ f.target = .file ports.tokenizer) ∧ f.status.toNat % 4 = 0) := by
  obtain ⟨c,ext⟩ := completeCalm returned calm done_
  apply (ProvableZdr.Gate.FrameProofs.safe_after_decision safe hist before step).opened fd f
  have same : c.task = t := Option.some.inj ((TaskAt.lookup c.toTaskAt).symm.trans row)
  have back : u.external.task? tid = some {c.task with phase := .user} := by
    rw [ext,task?_setTask,ite_eq_left rfl]
  have atTab : u.external.fileTable? t.fileTable = some table := by
    rw [ext]; exact tab
  have files : u.external.openFiles.openFiles.get? e.openFileId = some f := by
    rw [ext]; exact file
  simp only [descriptorFile?,back,Option.bind_eq_bind,Option.bind_some,same,atTab,slot,files]

/-- open: the loose rows at the raw kernel, and no driver row, since the descriptor naming one
would survive to `u`, where `Safe` allows only pipes and regular files. -/
theorem soloOpenFiles {loaded tid ports pre s ans u es raw r}
    (safe : Llama2c.PrefixSafe loaded tid ports) (hist : AdmittedEdges loaded pre s)
    (before : ∀ e ∈ pre, Ladder.exitStatus? e.events = none)
    (site : SoloSite tid ports.source s.external) (facts : SoloFacts tid s.external)
    (cur : s.external.current = some tid) (flags : raw.arg2 = Llama2c.openFlagsRO)
    (ran : Syscalls.execute s.external 2 raw ans (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) (step : Engine.step P s (.reply ans) = .next u es) :
    SoloSiteFiles tid ports.source r.kernel := by
  obtain ⟨rows,tasks⟩ := soloOpenRaw site.toFiles cur flags ran
  obtain ⟨value,returned⟩ := (soloOpen ⟨facts,SoloFileRows.nonSocket site.toFiles.fileRows⟩ ran).2
  have calm (t) (row : r.kernel.task? tid = some t) (live : t.exitWork = none) :
      t.signalPending = false ∧ t.rseqNotify = false :=
    site.calm t (by simpa only [KernelData.task?,tasks] using row) live
  refine ⟨?_,rows.vms,rows.stdio,rows.host⟩
  intro id f got
  rcases rows.files id f got with row | ⟨⟨d,driver⟩,t,table,fd,e,trow,tab,slot,named⟩
  · exact row
  · exfalso
    rcases opened_fd_file_after safe hist before returned calm done_ step trow tab slot (named ▸ got) with
      ⟨_,eq⟩ | ⟨_,eq⟩ | ⟨eq | eq,_⟩ <;> rw [driver] at eq <;> cases eq

end Open

section ExitGroup
open LinuxUserProofs.VM

/-! ### exit_group

The walk of `soloGroupG` (`SoloGroupStages.lean`), carrying the rows. The commit stages the
caller's exit, so descriptors 0 to 2 are no longer required; the stages and the notification
keep the descriptions and the KVM table (`Pid1Entries.FsContextNotify.resources`). -/

/-- The local process facts and the rows, through an inline exit. -/
abbrev SoloRawS (tid : Tid) (source : PipeId) (k : KernelData) := SoloRaw tid k ∧ SoloSiteFiles tid source k

namespace SoloSiteFiles

theorem dead {tid source k u} (h : SoloSiteFiles tid source k) (files : u.openFiles = k.openFiles)
    (kvm : u.drivers.kvm = k.drivers.kvm) (gone : ∀ t, u.task? tid = some t → t.exitWork = none → False) :
    SoloSiteFiles tid source u :=
  ⟨fun id f hit => h.files id f (files ▸ hit),kvm ▸ h.vms,fun t row live => (gone t row live).elim,
    fun t row live => (gone t row live).elim⟩

theorem resources {tid source k u} (h : SoloSiteFiles tid source k)
    (res : Pid1Entries.FsContextNotify.resources u = Pid1Entries.FsContextNotify.resources k)
    (gone : ∀ t, u.task? tid = some t → t.exitWork = none → False) : SoloSiteFiles tid source u := by
  simp only [Pid1Entries.FsContextNotify.resources,Prod.mk.injEq] at res
  exact h.dead res.1.2.2.2.2.2.1 res.1.2.2.2.2.2.2 gone

theorem exiting {tid source} {k v : KernelData} (h : SoloSiteFiles tid source k) (w : Task.ExitWork)
    (files : v.openFiles = k.openFiles) (kvm : v.drivers.kvm = k.drivers.kvm) :
    SoloSiteFiles tid source {v.modifyTask tid (fun t => {t with phase := .exiting w}) with current := none} := by
  refine h.dead files kvm (fun t row live => ?_)
  change (v.modifyTask tid _).task? tid = some t at row
  rw [task?_modifyTask] at row
  simp only [ite_true,Option.map_eq_some_iff] at row
  obtain ⟨_,_,rfl⟩ := row
  simp [Task.exitWork] at live

end SoloSiteFiles

theorem SoloRawS.current {tid source k} (h : SoloRawS tid source k) (sel : Option Tid) :
    SoloRawS tid source {k with current := sel} :=
  ⟨⟨⟨⟨h.1.1.1.owner,h.1.1.1.group⟩,h.1.1.2.1,h.1.1.2.2⟩,h.1.2⟩,h.2.same⟩

/-- `soloAdvanceG`, carrying the rows. -/
theorem soloAdvanceS {tid source work clear} {ctx last : Context} {out task}
    (h : SoloRawS tid source ctx.kernel) (ordinary : tid.toProcessId ≠ .namespaceInit)
    (cur : ctx.kernel.current = some tid) (row : ctx.kernel.task? tid = some task)
    (phase : task.phase = .exiting work)
    (ran : (Exit.advance work clear).run ctx = .ok (out,last)) : SoloRawS tid source last.kernel := by
  refine ⟨soloAdvanceRaw h.1 ordinary cur row phase ran,?_⟩
  have wait : work.wait = none := by simpa only [phase,SoloMode] using h.1.1.2.1 tid task row
  cases stage : work.stage with
  | cleanup =>
    have waits : GateWaits ctx.kernel := by
      intro id t entry wt hit blocked
      have mode := h.1.1.2.1 id t hit
      simp only [blocked,SoloMode] at mode
    obtain ⟨_,v,w,frame,_,eq⟩ := cleanupRaw cur row waits stage ran
    rw [eq]
    cases frame
    exact h.2.exiting w rfl rfl
  | release =>
    let k := ctx.kernel
    let base := finishExitStage k tid work .notify
    let marked := {task with phase := .exiting {work with stage := .notify}}
    have one := h.1.1.1.singleton row
    have rows : base.tasks.toList = [(tid,marked)] :=
      (privconst% LinuxUserProofs.VM.ExitStaged LinuxUserProofs.VM.aloneModify) k tid task _ row one
    -- lean-x86: the release arm matches on `releaseDeparted` (`Except String KernelData`)
    -- and installs the result with `setReleased`.
    have released : base.releaseDeparted [task] = .ok base :=
      releaseDeparted_terminal (k := base) (departed := [task])
        (by simp [rows,marked,Task.holdsResources,Task.exitWork])
    have raw := exit_release_run k tid task work clear ctx.answers ctx.events ctx.failedGrowths ctx.cpu cur row stage
    rw [released] at raw
    rw [raw] at ran
    first
      | (cases ran; exact h.2.exiting _ rfl rfl)
      | (simp only [setReleased_run] at ran; cases ran; exact h.2.exiting _ rfl rfl)
      | (rw [setReleased_run] at ran; cases ran; exact h.2.exiting _ rfl rfl)
  | notify =>
    obtain ⟨proc,group,_⟩ := h.1.1.1.group task row
    have pid := (h.1.1.1.owner _ _ row).2
    have group : ctx.kernel.process? task.process = some proc := pid ▸ group
    let retired := retireExitTask ctx.kernel tid task.process
    have empty := (privconst% LinuxUserProofs.VM.ExitStaged LinuxUserProofs.VM.retired_empty)
      ctx.kernel tid task row (h.1.1.1.singleton row)
    obtain ⟨f,_,lookup⟩ := (privconst% LinuxUserProofs.VM.ExitStaged LinuxUserProofs.VM.ProcessesKept.retire)
      ctx.kernel tid task.process task.process
    have entry : retired.process? task.process = some (f proc) := by rw [lookup,group]; rfl
    obtain ⟨adopted,q,reparent,gone,found,_,_,_⟩ := reparent_last_ordinary retired tid task (f proc)
      ctx empty entry (by simp [ProcessId.requireNotGlobalInit,pid,ordinary])
      (fun bad => (ordinary (pid ▸ bad)).elim)
    have resRetired : Pid1Entries.FsContextNotify.resources retired = Pid1Entries.FsContextNotify.resources ctx.kernel :=
      (privconst% ProvableZdr.Gate.Proof.Sub.Pid1Entries.FsContextExit
        ProvableZdr.Gate.Proof.Pid1Entries.FsContextExit.retired) ctx.kernel tid task.process
    have resAdopted := Pid1Entries.FsContextNotify.reparent reparent
    have list : adopted.tasks.toList = [] := List.isEmpty_iff.mp ((Std.TreeMap.isEmpty_toList).trans gone)
    have check : ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.checkInitExit) adopted task.process).run ctx = .ok ((),ctx) := by
      run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
        `LinuxUser.Syscalls.Exit `LinuxUser.Syscalls.Exit.checkInitExit))))
      simp [ProcessId.requireNotGlobalInit,pid,ordinary]; rfl
    have currentTask : ctx.kernel.currentTask? = some task := by simp [KernelData.currentTask?,cur,row]
    have absent : ∀ t, adopted.task? tid = some t → False := by
      intro t hit
      have none : adopted.task? tid = none := Std.TreeMap.getElem?_of_isEmpty gone
      rw [none] at hit; cases hit
    suffices both : Pid1Entries.FsContextNotify.resources last.kernel = Pid1Entries.FsContextNotify.resources adopted ∧
        last.kernel.task? tid = adopted.task? tid by
      exact h.2.resources (both.1.trans (resAdopted.trans resRetired))
        (fun t hit _ => absent t (both.2 ▸ hit))
    simp only [Exit.advance,getCurrent,getCurrentTask,cur,currentTask,stage,
      StateT.run_bind,StateT.run_get,pure_bind,StateT.run_pure] at ran
    simp only [retired,retireExitTask] at reparent
    rw [reparent] at ran
    simp only [bind,Except.bind,list,List.any_nil,Bool.false_eq_true,ite_false] at ran
    simp only [StateT.bind,StateT.run] at check ran
    rw [check] at ran
    simp only [bind,Except.bind,found,finishProcess_last adopted _ q _ _ found gone] at ran
    cases parent : q.parentThread.isSome <;> simp only [parent,Bool.false_eq_true,ite_false,ite_true] at ran
    · cases ep : q.externalParent.isNone <;> rw [ep] at ran <;> cases ran <;> exact ⟨rfl,rfl⟩
    · cases ran

/-- `soloRunStagesG`, carrying the rows. -/
theorem soloRunStagesS {tid source} (ordinary : tid.toProcessId ≠ .namespaceInit) (who stages clear) :
    Files.WriteActions.KernelKeeps (SoloRawS tid source) (Exit.runStages who stages clear) := by
  intro ctx last v h ran
  unfold Exit.runStages at ran
  obtain ⟨_,mid,looped,tail⟩ := run_bind_ok ran
  cases tail
  refine Walk.loop_kept _ _ (fun due _ c l v inv body => ?_) h looped
  have action := Transfers.run_get_bind body
  try dsimp only at action
  split at action
  · rename_i work picked
    split at action
    · obtain ⟨_,c1,set,rest⟩ := run_bind_ok action
      cases set
      obtain ⟨_,c2,advanced,finish⟩ := run_bind_ok rest
      cases finish
      obtain ⟨t,row,exiting⟩ := Option.bind_eq_some_iff.mp picked
      have phase : t.phase = .exiting work := by
        unfold Task.exitWork at exiting
        split at exiting
        · cases exiting; assumption
        · contradiction
      obtain rfl := (inv.1.1.1.owner who t row).1
      exact soloAdvanceS (ctx := {c with kernel := {c.kernel with current := some who}})
        (inv.current _) ordinary rfl row phase advanced
    · cases action; exact inv
  · cases action; exact inv

/-- Group commitment keeps the resources, and stages the caller when it commits the caller's group. -/
private theorem soloCommitS {tid source pid status} :
    Files.WriteActions.KernelKeeps (SoloRawS tid source)
      ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.commitGroup) pid status) := by
  intro ctx last members h ran
  refine ⟨(privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SoloGroupExit
    ProvableZdr.Gate.Proof.Extra.EngineReplay.soloCommit) h.1 ran,?_⟩
  rw [Files.commit_group_eq] at ran
  simp only [StateT.run_bind,StateT.run_get,pure_bind] at ran
  cases chosen : ctx.kernel.process? pid with
  | none => rw [chosen] at ran; contradiction
  | some group =>
    rw [chosen] at ran
    cases ran
    dsimp only
    have res (v : KernelData) (xs : List (Tid × Task)) (st)
        (initial : Pid1Entries.FsContextNotify.resources v = Pid1Entries.FsContextNotify.resources ctx.kernel) :
        Pid1Entries.FsContextNotify.resources (xs.foldl (fun k p => Exit.beginThread k p.1 p.2 st false) v) =
          Pid1Entries.FsContextNotify.resources ctx.kernel := by
      apply List.foldlRecOn (motive := fun k : KernelData =>
        Pid1Entries.FsContextNotify.resources k = Pid1Entries.FsContextNotify.resources ctx.kernel) _ _ initial
      rintro k prev ⟨i,t⟩ _
      exact (Pid1Entries.FsContextExit.beginThread k i t _ false).trans prev
    have own := h.1.1.1
    cases atTask : ctx.kernel.task? tid with
    | some t =>
      by_cases same : pid = t.process
      · subst pid
        have leaders : Procs.TaskLeaders ctx.kernel := by
          intro id v hit
          obtain ⟨rfl,eq⟩ := own.owner _ _ hit
          exact eq
        exact h.2.resources (res _ _ _ rfl)
          (fun v hit active => KfSigkill.staged_exiting leaders atTask group status v hit active)
      · have noMembers : ctx.kernel.threadsInOrder pid = [] := by
          simp [KernelData.threadsInOrder,own.singleton atTask,Ne.symm same]
        rw [noMembers]
        exact h.2.same
    | none =>
      have empty : ctx.kernel.tasks.toList = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        rintro ⟨id,v⟩ mem
        have row := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem
        obtain ⟨rfl,_⟩ := own.owner _ _ row
        cases atTask.symm.trans row
      have noMembers : ctx.kernel.threadsInOrder pid = [] := by simp [KernelData.threadsInOrder,empty]
      rw [noMembers]
      exact h.2.same

/-- `soloGroupG`, carrying the rows. -/
private theorem soloGroupS {tid source} {ctx last : Context} {status out} (h : SoloRawS tid source ctx.kernel)
    (ordinary : tid.toProcessId ≠ .namespaceInit) (body : (Exit.group status).run ctx = .ok (out,last)) :
    SoloRawS tid source last.kernel := by
  unfold Exit.group at body
  obtain ⟨who,c1,getId,afterId⟩ := run_bind_ok body
  obtain ⟨same,sel⟩ := run_getCurrent getId
  subst c1
  obtain ⟨task,c2,getTask,afterTask⟩ := run_bind_ok afterId
  obtain ⟨same,atTask⟩ := run_getCurrentTask getTask
  subst c2
  have read := Transfers.run_get_bind afterTask
  try dsimp only at read
  obtain ⟨_,c3,checked,afterCheck⟩ := run_bind_ok read
  rw [Files.check_init_exit_eq] at checked
  cases permitted : task.process.requireNotGlobalInit ctx.kernel.hostFacts.nestedPidNamespace with
  | error err => rw [permitted] at checked; contradiction
  | ok v =>
    simp only [permitted,liftRequire] at checked
    cases checked
    obtain ⟨members,c4,commit,afterCommit⟩ := run_bind_ok afterCheck
    have marked : SoloRawS tid source c4.kernel := soloCommitS h commit
    have unguarded := Walk.run_unless afterCommit
    obtain ⟨yield,c5,readYield,afterYield⟩ := run_bind_ok unguarded
    -- lean-x86: `Exit.YieldChoice.read` and `Exit.LastHolderChoice.read` replace
    -- `yieldRequested` and the clear-tid answer; both only read.
    have kept := Walk.Reads.yieldChoice readYield
    split at afterYield
    · obtain ⟨_,_,set,done_⟩ := run_bind_ok afterYield
      cases set; cases done_
      exact (kept ▸ marked : SoloRawS tid source c5.kernel).current none
    · have k := Transfers.run_get_bind afterYield
      try dsimp only at k
      obtain ⟨choice,c6,answer,rest⟩ := run_bind_ok k
      have same := Walk.Reads.lastHolder _ _ answer
      have finish {clear : Option Bool} {f : Tid × Task → PUnit → SysM (ForInStep PUnit)}
          {c l : Context} {o : Outcome} (prior : SoloRawS tid source c.kernel)
          (each : ∀ x r, Files.WriteActions.KernelKeeps (SoloRawS tid source) (f x r))
          (ran : (do
            Exit.runStages who [.cleanup,.release,.notify] clear
            forIn c5.kernel.tasks.toList PUnit.unit f
            pure Outcome.exits).run c = .ok (o,l)) : SoloRawS tid source l.kernel := by
        obtain ⟨_,c7,staged,afterStage⟩ := run_bind_ok ran
        have alive := soloRunStagesS ordinary _ _ _ prior staged
        obtain ⟨_,c8,looped,tail⟩ := run_bind_ok afterStage
        cases tail
        exact Walk.loop_kept _ _ (fun x _ _ _ _ => each x ⟨⟩) alive looped
      obtain ⟨holder,admitted⟩ := choice
      try dsimp only at rest
      apply finish (same ▸ kept ▸ marked) _ rest
      intro x r
      split
      · apply Files.WriteActions.KernelKeeps.seq (soloRunStagesS ordinary _ _ _)
        intro _; exact Files.WriteActions.KernelKeeps.ret _
      · exact Files.WriteActions.KernelKeeps.ret _

set_option maxHeartbeats 600000 in
/-- exit_group stages the caller's exit, after which descriptors 0 to 2 are not required, and
keeps every description and the KVM table. -/
theorem soloExitGroupFiles {tid source k raw answers cpu r} (h : SoloSiteFiles tid source k)
    (facts : SoloFacts tid k) (ordinary : tid.toProcessId ≠ .namespaceInit)
    (ran : Syscalls.execute k 231 raw answers cpu = .ok r) : SoloSiteFiles tid source r.kernel := by
  have start : SoloRawS tid source k := ⟨⟨facts,SoloFileRows.nonSocket h.fileRows⟩,h⟩
  suffices both : SoloRawS tid source r.kernel from both.2
  apply Walk.dispatch_noKvm (handler := fun a => growingStacks (Exit.group (a.arg1.setWidth 32)))
    (fun held => held.2.noKvm) rfl _ ran
  intro last out body
  apply KernelFrame.stack_retries (Q := fun _ u => SoloRawS tid source u) _ body
  intro c l v grows actual
  exact soloGroupS ⟨start.1.quiet grows.quiet,start.2.grows grows⟩ ordinary actual

end ExitGroup

/-- `soloIOFileFrames` (`SoloFramesIO.lean`): the frame through read,
write, readv and writev. -/
def SoloIOFiles : Prop :=
  ∀ {loaded tid ports past s nr raw answers cpu r}, Llama2c.PrefixSafe loaded tid ports →
    AdmittedEdges loaded past s → (∀ e ∈ past, Ladder.exitStatus? e.events = none) →
    SoloFacts tid s.external → SoloSiteFiles tid ports.source s.external →
    tid.toProcessId ≠ .namespaceInit → s.external.current = some tid →
    (nr = 0 ∨ nr = 1 ∨ nr = 19 ∨ nr = 20) → Syscalls.execute s.external nr raw answers cpu = .ok r →
    SoloSiteFiles tid ports.source r.kernel

/-- The raw frames by number, from the transfers' frame. -/
theorem soloRawFileFrames_of (io : SoloIOFiles) : SoloRawFileFrames := by
  intro loaded tid ports pre s ans u es call r safe ordinary hist before facts site ok pending ran done_ step _
  have h := site.toFiles
  have cur := call.selected
  rcases Copies.soloNumbers ok with read | write | number | opn | close | ioctl | arch | basic
  · rcases read with n | n <;> rw [n] at ran
    · exact io safe hist before facts h ordinary cur (.inl rfl) ran
    · exact io safe hist before facts h ordinary cur (.inr (.inr (.inl rfl))) ran
  · rcases write with n | n <;> rw [n] at ran
    · exact io safe hist before facts h ordinary cur (.inr (.inl rfl)) ran
    · exact io safe hist before facts h ordinary cur (.inr (.inr (.inr rfl))) ran
  · rw [number] at ran
    exact soloExitGroupFiles h facts ordinary ran
  · have flags : (Engine.syscallArguments call.entry.context).arg2 = Llama2c.openFlagsRO := by
      rw [opn] at ok
      have picked : ((Engine.syscallArguments call.entry.context).arg2 == Llama2c.openFlagsRO) = true := ok
      exact beq_iff_eq.mp picked
    rw [opn] at ran
    exact soloOpenFiles safe hist before site facts cur flags ran done_ step
  · have fd : Llama2c.fdIn (Engine.syscallArguments call.entry.context).arg1 [3,4] = true := by
      rw [close] at ok
      exact ok
    rw [close] at ran
    exact soloCloseFiles h fd ran
  · rw [ioctl] at ran
    exact soloIoctlFiles h cur ran
  · rw [arch.1] at ran
    exact soloArchFiles h call arch.2 ran
  · exact soloBasicFileFrames h (by
      rcases basic with n | n | n | n | n | n <;> rw [n] <;> simp) ran

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
