import ProvableZdr.Gate.Proof.Machine.PrefixDecisions
import ProvableZdr.Gate.Proof.Machine.ChildCensus
import ProvableZdr.Gate.Proof.Machine.ChildExecve
import ProvableZdr.Gate.Proof.Machine.ChildArch
import ProvableZdr.Gate.Proof.CrossTask
import ProvableZdr.Gate.LinuxLemmas.Syscall

/-!
# `AvoidRel` for non-transfer, non-exit, non-exec syscalls (`PrefixSyscallsA`)

Introduces `NoKvmDevice`, `KCur` (current-task-preserving `KWalk` combinators carrying `PrefixData`
and `NoKvmDevice` preservation), and proves `AvoidRel P` + `NoKvmDevice` preservation for 23 of the
30 syscalls in `childReplyNumbers`:
`pause` (34), `setresuid` (117), `setresgid` (119), `set_tid_address` (218), `getrandom` (318),
`clock_gettime` (228), `clock_nanosleep` (230), `prlimit64` (302), `mprotect` (10), `munmap` (11),
`brk` (12), `lseek` (8), `mmap` (9), `wait4` (61), `kill` (62), `connect` (42), `close` (3),
`dup2` (33), `socket` (41), `pipe2` (293), `arch_prctl` (158), `open` (2), and `fork` (57).
-/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls CallSetup

/-! ## `NoKvmDevice` and filesystem metadata preservation -/

/-- No inode in the filesystem is the KVM character device (`10:232`). -/
def NoKvmDevice (k : KernelData) : Prop :=
  ∀ id md, k.fileSystem.metadata.get? id = some md →
    md.kind ≠ .device (.known .character Driver.kvmNumber)

namespace NoKvmDevice

theorem of_sameMetadata {k u : KernelData} (h : u.fileSystem.metadata = k.fileSystem.metadata)
    (hk : NoKvmDevice k) : NoKvmDevice u := fun id md found =>
  hk id md (h ▸ found)

theorem createRegular {k : KernelData} {parent : FileId} {name : List UInt8}
    {md : FileMetadata} {file : FileId} (hk : NoKvmDevice k) (hreg : md.kind = .regular) :
    NoKvmDevice { k with fileSystem := k.fileSystem.createRegular parent name md file } := by
  intro id m hm
  -- lean-x86 inlines the entry creation into `FileSystem.createRegular`.
  simp only [FileSystem.createRegular, FileSystem.modifyDirectory,
    Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert] at hm
  split at hm
  · cases hm; rw [hreg]; nofun
  · exact hk id m (by simpa [Std.TreeMap.get?_eq_getElem?] using hm)

theorem fillHoles_meta (k : KernelData) (file : FileId) (indices : List Nat) :
    (k.fillHoles file indices).fileSystem.metadata = k.fileSystem.metadata := by
  induction indices generalizing k with
  | nil => rfl
  | cons x xs ih =>
    unfold KernelData.fillHoles
    rw [List.foldl_cons]
    change (KernelData.fillHoles _ file xs).fileSystem.metadata = k.fileSystem.metadata
    rw [ih]
    dsimp only
    repeat' first | rfl | split

theorem syncFile_meta (k : KernelData) (file : FileId) :
    (k.syncFile file).fileSystem.metadata = k.fileSystem.metadata := by
  unfold KernelData.syncFile
  dsimp only
  split
  · rfl
  · split <;> exact fillHoles_meta k file _

theorem truncateFileContents {k : KernelData} {file : FileId} {size : Nat} (hk : NoKvmDevice k) :
    NoKvmDevice (k.truncateFileContents file size) := by
  unfold KernelData.truncateFileContents
  split
  · exact hk
  · exact of_sameMetadata (syncFile_meta _ file) hk

theorem truncateFile {k : KernelData} {file : FileId} {size : Nat} {cred : Credentials}
    (hk : NoKvmDevice k) : NoKvmDevice (k.truncateFile file size cred) := by
  unfold KernelData.truncateFile
  split
  · exact hk
  · intro id md hm
    simp only [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_modify] at hm
    have h0 := truncateFileContents (file := file) (size := size) hk
    split at hm
    · obtain ⟨old, was, rfl⟩ := Option.map_eq_some_iff.mp hm
      have hkind : (old.removePrivileges cred).kind = old.kind := by
        unfold FileMetadata.removePrivileges; split <;> rfl
      rw [hkind]
      exact h0 file old (by simpa [Std.TreeMap.get?_eq_getElem?] using was)
    · exact h0 id md (by simpa [Std.TreeMap.get?_eq_getElem?] using hm)

theorem removeFilePrivileges {k : KernelData} {file : FileId} {cred : Credentials}
    (hk : NoKvmDevice k) : NoKvmDevice (k.removeFilePrivileges file cred) := by
  intro id md hm
  unfold KernelData.removeFilePrivileges at hm
  simp only [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_modify] at hm
  split at hm
  · obtain ⟨old, was, rfl⟩ := Option.map_eq_some_iff.mp hm
    have hkind : (old.removePrivileges cred).kind = old.kind := by
      unfold FileMetadata.removePrivileges; split <;> rfl
    rw [hkind]
    exact hk file old (by simpa [Std.TreeMap.get?_eq_getElem?] using was)
  · exact hk id md (by simpa [Std.TreeMap.get?_eq_getElem?] using hm)

theorem writeFile {k : KernelData} {file : FileId} {pos : Nat} {bytes : List UInt8}
    (hk : NoKvmDevice k) : NoKvmDevice (k.writeFile file pos bytes) := by
  unfold KernelData.writeFile
  split
  · exact hk
  · split
    · exact of_sameMetadata (syncFile_meta _ file) hk
    · exact hk
    · exact hk

theorem grow {k : KernelData} {id : AddressSpaceId} {start count perm kind} (hk : NoKvmDevice k) :
    NoKvmDevice (StackGrowth.grow k id start count perm kind) := by
  unfold StackGrowth.grow; split <;> exact hk

theorem copyToUser_meta {k u : KernelData} {addr : Nat} {bytes : List UInt8}
    (hw : k.copyToUser addr bytes = some u) : u.fileSystem.metadata = k.fileSystem.metadata := by
  unfold KernelData.copyToUser at hw
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hw
  obtain ⟨task, _, _, _, _, _, rfl⟩ := hw
  have go (n page : Nat) (s : KernelData) :
      (KernelData.copyFilePages.go task.space s page n).fileSystem.metadata = s.fileSystem.metadata := by
    induction n generalizing s page with
    | zero => rfl
    | succ n ih =>
      simp only [KernelData.copyFilePages.go]
      split <;> try rfl
      split <;> try rfl
      split <;> try rfl
      cases got : s.copyFilePage task.space page with
      | none => exact ih _ _
      | some ch =>
        have hch : ch.fileSystem.metadata = s.fileSystem.metadata := by
          unfold KernelData.copyFilePage at got
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at got
          obtain ⟨_, _, ⟨_, _⟩, _, rfl⟩ := got; rfl
        exact (ih _ _).trans hch
  unfold KernelData.copyFilePages
  split <;> first | rfl | exact go _ _ k

theorem failedStore_meta (k : KernelData) (addr n : Nat) :
    (k.failedStore addr n).fileSystem.metadata = k.fileSystem.metadata := by
  unfold KernelData.failedStore
  cases k.currentTask? with
  | none => rfl
  | some t =>
    dsimp only; split; rfl; split; rfl
    suffices ∀ (l : List Nat) (s : KernelData),
        (l.foldl (fun state page => (state.copyFilePage t.space page).getD state) s).fileSystem.metadata =
          s.fileSystem.metadata from this _ k
    intro l; induction l with
    | nil => intro _; rfl
    | cons pg rest ih =>
      intro s; rw [List.foldl_cons]
      cases hcf : s.copyFilePage t.space pg with
      | none => exact ih s
      | some ch =>
        have hch : ch.fileSystem.metadata = s.fileSystem.metadata := by
          unfold KernelData.copyFilePage at hcf
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hcf
          obtain ⟨_, _, ⟨_, _⟩, _, rfl⟩ := hcf; rfl
        exact (ih ch).trans hch

private theorem finalResult_found {files : FileSystem} {cur : FileId} {dirOnly : Bool}
    {file : FileId} {md : FileMetadata}
    (h : (privconst% LinuxUser.FileSystem.Resolve LinuxUser.FileSystem.finalResult)
      files cur dirOnly = .found file md) :
    files.metadata.get? file = some md := by
  revert h
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.FileSystem.Resolve `LinuxUser.FileSystem.finalResult))))
  intro h
  cases hm : files.metadata.get? cur with
  | none => rw [hm] at h; cases h
  | some m =>
    rw [hm] at h; dsimp only at h
    cases hk : m.kind <;> rw [hk] at h <;> dsimp only at h <;>
      first | (cases h; exact hm) | (split at h <;> cases h; exact hm)

private theorem searchableDirectory_ne_found {files : FileSystem} {cred : Credentials}
    {cur : FileId} {file : FileId} {md : FileMetadata}
    (h : (privconst% LinuxUser.FileSystem.Resolve LinuxUser.FileSystem.searchableDirectory)
      files cred cur = .error (.found file md)) : False := by
  revert h
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.FileSystem.Resolve `LinuxUser.FileSystem.searchableDirectory))))
  intro h
  repeat' first | cases h | split at h

private theorem parentDirectory_ne_found {files : FileSystem} {m : FileMetadata} {d : Directory}
    {file : FileId} {md : FileMetadata}
    (h : (privconst% LinuxUser.FileSystem.Resolve LinuxUser.FileSystem.parentDirectory)
      files m d = .error (.found file md)) : False := by
  revert h
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.FileSystem.Resolve `LinuxUser.FileSystem.parentDirectory))))
  intro h
  repeat' first | cases h | split at h

private theorem walk_found {files : FileSystem} {cred : Credentials} {pol : FinalComponentPolicy}
    {file : FileId} {md : FileMetadata} :
    ∀ (rem : Nat) (comps : List (List UInt8)) (cur : FileId) (dirOnly : Bool),
      (privconst% LinuxUser.FileSystem.Resolve LinuxUser.FileSystem.walk)
        files cred pol rem cur comps dirOnly = ResolveResult.found file md →
      files.metadata.get? file = some md := by
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ihRem =>
    intro comps
    induction comps with
    | nil =>
      intro cur dirOnly h
      revert h
      run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
        `LinuxUser.FileSystem.Resolve `LinuxUser.FileSystem.walk))))
      intro h
      exact finalResult_found h
    | cons comp rest ihComp =>
      intro cur dirOnly h
      revert h
      run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
        `LinuxUser.FileSystem.Resolve `LinuxUser.FileSystem.walk))))
      intro h
      dsimp only at h
      split at h
      · cases h; exact (searchableDirectory_ne_found (by assumption)).elim
      · split at h
        · exact ihComp _ _ h
        · split at h
          · split at h
            · cases h; exact (parentDirectory_ne_found (by assumption)).elim
            · exact ihComp _ _ h
          · split at h
            · cases h
            · split at h
              · cases h
              · split at h
                · repeat' first | cases h | split at h
                · repeat' first | cases h | split at h
                · cases h
                · rename_i f _
                  cases hm : files.metadata.get? f with
                  | none => rw [hm] at h; cases h
                  | some m =>
                    rw [hm] at h; dsimp only at h
                    repeat' first
                      | exact ihComp _ _ h
                      | exact ihRem _ (Nat.lt_succ_self _) _ _ _ h
                      | (cases h; exact hm)
                      | cases h
                      | split at h

theorem resolveFrom_found {files : FileSystem} {start : FileId} {cred : Credentials}
    {bytes : List UInt8} {pol : FinalComponentPolicy} {file : FileId} {md : FileMetadata}
    (h : files.resolveFrom start cred bytes pol = .found file md) :
    files.metadata.get? file = some md := by
  unfold FileSystem.resolveFrom at h
  dsimp only at h
  repeat' first
    | exact walk_found _ _ _ _ h
    | cases h
    | split at h

theorem openLookup_found {k : KernelData} {rs : Files.Open.Resources} {req : Files.Open.Request}
    {path : List UInt8} {file : FileId} {md : FileMetadata}
    (h : Files.Open.lookup k rs req path = .existing file md) :
    k.fileSystem.metadata.get? file = some md := by
  unfold Files.Open.lookup at h
  split at h <;> try cases h
  split at h <;> try cases h
  cases hres : k.fileSystem.resolveFrom _ rs.credentials path req.finalComponentPolicy with
  | error e => rw [hres] at h; cases e <;> cases h
  | gap _ => rw [hres] at h; cases h
  | absent _ _ =>
    rw [hres] at h; dsimp only at h
    repeat' first | cases h | split at h
  | found f m =>
    rw [hres] at h; dsimp only at h
    have hfm : f = file ∧ m = md := by
      repeat' first
        | (cases h; exact ⟨rfl, rfl⟩)
        | cases h
        | split at h
    obtain ⟨rfl, rfl⟩ := hfm
    exact resolveFrom_found hres

theorem openTarget {k next : KernelData} {req : Files.Open.Request}
    {file : FileId} {md : FileMetadata} {target : OpenTarget}
    (noKvm : NoKvmDevice k) (found : k.fileSystem.metadata.get? file = some md)
    (got : Files.Open.openTarget k req file md = .ok (target, next)) :
    next = k ∧ ∀ o, target ≠ .driver (.kvm o) := by
  have hs := Opens.opened_source got
  refine ⟨hs.1, fun o h => ?_⟩
  unfold Files.Open.openTarget at got
  split at got
  · cases got; cases h
  · cases hk : md.kind <;> rw [hk] at got <;> dsimp only at got <;> try (cases got; try cases h)
    rename_i dev
    unfold KernelData.openDevice at got
    cases hdev : dev with
    | unknown => rw [hdev] at got; cases got
    | known kind number =>
      rw [hdev] at got; dsimp only at got
      cases hreg : Driver.registered? k.hostFacts.nsmMinor (.known kind number) with
      | none => rw [hreg] at got; cases got
      | some drv =>
        rw [hreg] at got; dsimp only at got
        cases drv with
        | null =>
          simp only [Driver.open, Except.map] at got
          cases got; cases h
        | nsm =>
          simp only [Driver.open, Except.map] at got
          cases got; cases h
        | kvm =>
          have hmem : kind = .character ∧ number = Driver.kvmNumber := by
            unfold Driver.registered? Driver.all at hreg
            simp only [List.find?_cons, Driver.ranges, List.any_cons, List.any_nil,
              Bool.or_false, DeviceRange.contains, DeviceRange.single] at hreg
            split at hreg
            · cases hreg
            · split at hreg
              · rename_i hhit
                simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hhit
                obtain ⟨⟨⟨hk1, hm1⟩, hlo⟩, hhi⟩ := hhit
                have hkind : kind = .character := by cases kind <;> first | rfl | cases hk1
                refine ⟨hkind, ?_⟩
                cases number; dsimp only [Driver.kvmNumber] at hm1 hlo hhi ⊢
                congr 1; omega; omega
              · split at hreg <;> cases hreg
          obtain ⟨rfl, rfl⟩ := hmem
          exact noKvm file md found (by rw [hk, hdev])

end NoKvmDevice

/-! ## Additional `AvoidRel` primitives -/

namespace AvoidRel

theorem copyToUser_any {P : Nat → Prop} {k u : KernelData} {addr : Nat} {bytes : List UInt8}
    (written : k.copyToUser addr bytes = some u)
    (ok : k.current ≠ some pid1 ∨ ∀ i < bytes.length, ¬ P (addr + i)) :
    AvoidRel P k u := by
  cases hcur : k.current with
  | none =>
    unfold KernelData.copyToUser KernelData.currentTask? at written
    simp [hcur] at written
  | some tid =>
    by_cases h1 : tid = pid1
    · subst h1
      rcases ok with hne | hdisj
      · exact (hne hcur).elim
      · exact copyToUser_parent hcur written hdisj
    · exact copyToUser_peer hcur h1 written

theorem of_openFiles {P : Nat → Prop} {k : KernelData} (openFiles : OpenFileTable)
    (hkvm : VM.NoKvm k → ∀ id f, openFiles.openFiles.get? id = some f → ∀ o, f.target ≠ .driver (.kvm o)) :
    AvoidRel P k { k with openFiles := openFiles } :=
  of_bss (fun _ => BssStep.of_tables rfl rfl rfl (fun _ t h => ⟨t, h, rfl⟩) rfl)
    (fun pk => pk.defaultActions) (fun pk => pk.seccomp) (fun pk => pk.rseq)
    (fun pk => pk.noNotify) (fun pk => pk.noPendingExecs) (fun pk => pk.noExecPhase)
    (fun pk => pk.noStarting) (fun pk => pk.waits) (fun pk => pk.pid1Settled)
    (fun pk => pk.sockets) (fun pk => ⟨hkvm pk.noKvm, pk.noKvm.vms⟩)
    (fun pk => pk.bssValid.of_sameSpace0 rfl pk.bssValid.pid1Space (Nat.le_refl _))

theorem installOpenFile {P : Nat → Prop} (k : KernelData) (table : FileTableId)
    (fd : DescriptorNumber) (file : OpenFile) (flag : Bool)
    (notKvm : ∀ o, file.target ≠ .driver (.kvm o)) :
    AvoidRel P k (k.installOpenFile table fd file flag) :=
  of_bss (fun _ => BssStep.of_tables rfl rfl rfl (fun _ t h => ⟨t, h, rfl⟩) rfl)
    (fun pk => pk.defaultActions) (fun pk => pk.seccomp) (fun pk => pk.rseq)
    (fun pk => pk.noNotify) (fun pk => pk.noPendingExecs) (fun pk => pk.noExecPhase)
    (fun pk => pk.noStarting) (fun pk => pk.waits) (fun pk => pk.pid1Settled)
    (fun pk => pk.sockets)
    (fun pk => ⟨fun id f hf o => by
      rw [openFiles_installOpenFile] at hf
      split at hf
      · cases hf; exact notKvm o
      · exact pk.noKvm.files id f hf o, pk.noKvm.vms⟩)
    (fun pk => pk.bssValid.of_sameSpace0 rfl pk.bssValid.pid1Space (Nat.le_refl _))

theorem setOpenFileOffset {P : Nat → Prop} {k : KernelData} {id : OpenFileId} {old : OpenFile}
    (found : k.openFiles.openFiles.get? id = some old) (n : Nat) :
    AvoidRel P k (k.setOpenFileOffset id old n) :=
  of_openFiles _ fun hk i f hf o => by
    simp only [OpenFileTable.insert, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert] at hf
    split at hf
    · cases hf; exact hk.files id old found o
    · exact hk.files i f (by simpa [Std.TreeMap.get?_eq_getElem?] using hf) o

private theorem mapEpolls_noKvm {k : KernelData} (hk : VM.NoKvm k) (f : Epoll.State → Epoll.State) :
    ∀ id file, (k.openFiles.mapEpolls f).openFiles.get? id = some file →
      ∀ o, file.target ≠ .driver (.kvm o) := by
  intro id file got o
  simp only [OpenFileTable.mapEpolls, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_map] at got
  obtain ⟨before, was, rfl⟩ := Option.map_eq_some_iff.mp got
  have h0 := hk.files id before (by simpa [Std.TreeMap.get?_eq_getElem?] using was) o
  cases ht : before.target with
  | epoll st => simp [OpenTarget.testEpoll]
  | driver f => simpa [OpenTarget.testEpoll, ht] using h0
  | _ => simpa [OpenTarget.testEpoll] using h0

theorem notifyPipeReaders (P : Nat → Prop) (k : KernelData) (id : PipeId) (ev : BitVec 32) :
    AvoidRel P k (k.notifyPipeReaders id ev) :=
  of_openFiles _ fun hk => mapEpolls_noKvm hk _

theorem notifyPipeWriters (P : Nat → Prop) (k : KernelData) (id : PipeId) (ev : BitVec 32) :
    AvoidRel P k (k.notifyPipeWriters id ev) :=
  of_openFiles _ fun hk => mapEpolls_noKvm hk _

theorem setSocket_vsock (P : Nat → Prop) (k : KernelData) (id : SocketId) (st : Socket.VsockState) :
    AvoidRel P k (k.modifySocket id ({ · with protocolState := .vsock st })) :=
  of_bss (fun _ => BssStep.of_tables rfl rfl rfl (fun _ t h => ⟨t, h, rfl⟩) rfl)
    (fun pk => pk.defaultActions) (fun pk => pk.seccomp) (fun pk => pk.rseq)
    (fun pk => pk.noNotify) (fun pk => pk.noPendingExecs) (fun pk => pk.noExecPhase)
    (fun pk => pk.noStarting) (fun pk => pk.waits) (fun pk => pk.pid1Settled)
    (fun pk sid s hs => by
      simp only [KernelData.socket?, KernelData.modifySocket, SocketTable.socket?, SocketTable.modify,
        Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_modify] at hs
      split at hs
      · obtain ⟨old, _, rfl⟩ := Option.map_eq_some_iff.mp hs
        exact ⟨st, rfl⟩
      · exact pk.sockets sid s (by simpa [KernelData.socket?, SocketTable.socket?, Std.TreeMap.get?_eq_getElem?] using hs))
    (fun pk => ⟨pk.noKvm.files, pk.noKvm.vms⟩)
    (fun pk => pk.bssValid.of_sameSpace0 rfl pk.bssValid.pid1Space (Nat.le_refl _))

theorem allocateSocket_vsock (P : Nat → Prop) (k : KernelData) (sock : LinuxUser.Socket)
    (hvsock : ∃ st, sock.protocolState = .vsock st) :
    AvoidRel P k { k with sockets := (k.sockets.allocate sock).2 } :=
  of_bss (fun _ => BssStep.of_tables rfl rfl rfl (fun _ t h => ⟨t, h, rfl⟩) rfl)
    (fun pk => pk.defaultActions) (fun pk => pk.seccomp) (fun pk => pk.rseq)
    (fun pk => pk.noNotify) (fun pk => pk.noPendingExecs) (fun pk => pk.noExecPhase)
    (fun pk => pk.noStarting) (fun pk => pk.waits) (fun pk => pk.pid1Settled)
    (fun pk sid s hs => by
      simp only [KernelData.socket?, SocketTable.socket?, SocketTable.allocate,
        Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert] at hs
      split at hs
      · cases hs; exact hvsock
      · exact pk.sockets sid s (by simpa [KernelData.socket?, SocketTable.socket?, Std.TreeMap.get?_eq_getElem?] using hs))
    (fun pk => ⟨pk.noKvm.files, pk.noKvm.vms⟩)
    (fun pk => pk.bssValid.of_sameSpace0 rfl pk.bssValid.pid1Space (Nat.le_refl _))

theorem reapProcess (P : Nat → Prop) (k : KernelData) (pid : ProcessId) :
    AvoidRel P k (k.reapProcess pid) := by
  have htask (tid : Tid) (t : Task) (h : (k.reapProcess pid).task? tid = some t) :
      ∃ old, k.task? tid = some old ∧ t.space = old.space ∧ t.seccompFilters = old.seccompFilters ∧
        t.rseq = old.rseq ∧ t.rseqNotify = old.rseqNotify ∧
        (t.phase = old.phase ∨ ∃ e a u', old.phase = .blocked e (.child (.pid pid.leaderTid) a u') ∧
          t.phase = .blocked e (.child .stalePid a u')) := by
    simp only [KernelData.task?, KernelData.reapProcess, Std.TreeMap.get?_eq_getElem?,
      Std.TreeMap.getElem?_map] at h
    obtain ⟨old, was, rfl⟩ := Option.map_eq_some_iff.mp h
    refine ⟨old, by simpa [KernelData.task?, Std.TreeMap.get?_eq_getElem?] using was, ?_, ?_, ?_, ?_, ?_⟩
    · cases old.phase <;> try rfl
      rename_i e w; cases w <;> try rfl
      rename_i wt a u'; cases wt <;> try rfl
      dsimp only; split <;> rfl
    · cases old.phase <;> try rfl
      rename_i e w; cases w <;> try rfl
      rename_i wt a u'; cases wt <;> try rfl
      dsimp only; split <;> rfl
    · cases old.phase <;> try rfl
      rename_i e w; cases w <;> try rfl
      rename_i wt a u'; cases wt <;> try rfl
      dsimp only; split <;> rfl
    · cases old.phase <;> try rfl
      rename_i e w; cases w <;> try rfl
      rename_i wt a u'; cases wt <;> try rfl
      dsimp only; split <;> rfl
    · cases hph : old.phase with
      | blocked e w =>
        cases w with
        | child wt a u' =>
          cases wt with
          | pid wanted =>
            dsimp only
            by_cases heq : (wanted == pid.leaderTid) = true
            · rw [ite_eq_left heq]; have hw : wanted = pid.leaderTid := beq_iff_eq.mp heq; subst hw
              exact .inr ⟨e, a, u', rfl, rfl⟩
            · rw [ite_eq_right heq]; exact .inl hph
          | _ => exact .inl hph
        | _ => exact .inl hph
      | _ => exact .inl hph
  have hproc (id : ProcessId) (p : Process) (h : (k.reapProcess pid).process? id = some p) :
      ∃ old, k.process? id = some old ∧ p.signalActions = old.signalActions := by
    simp only [KernelData.process?, KernelData.reapProcess, Std.TreeMap.get?_eq_getElem?,
      Std.TreeMap.getElem?_erase] at h
    split at h
    · cases h
    · exact ⟨p, h, rfl⟩
  have hpid1Sp : ((k.reapProcess pid).task? pid1).map Task.space = (k.task? pid1).map Task.space := by
    cases h : (k.reapProcess pid).task? pid1 with
    | none =>
      cases h0 : k.task? pid1 with
      | none => rfl
      | some old =>
        simp only [KernelData.task?, KernelData.reapProcess, Std.TreeMap.get?_eq_getElem?,
          Std.TreeMap.getElem?_map] at h
        have h0' : k.tasks[pid1]? = some old := h0
        rw [h0'] at h; cases h
    | some t =>
      obtain ⟨old, was, sp, _⟩ := htask pid1 t h
      rw [was]; simp [sp]
  exact of_bss (fun _ => BssStep.of_tables rfl rfl rfl
      (fun tid t h => let ⟨old, was, sp, _⟩ := htask tid t h; ⟨old, was, sp.symm⟩) hpid1Sp)
    (fun pk id p h sig => by
      obtain ⟨old, was, act⟩ := hproc id p h
      simpa only [Process.action, act] using pk.defaultActions id old was sig)
    (fun pk i t h => by obtain ⟨old, was, _, sc, _⟩ := htask i t h; rw [sc]; exact pk.seccomp i old was)
    (fun pk i t h => by obtain ⟨old, was, _, _, rs, _⟩ := htask i t h; rw [rs]; exact pk.rseq i old was)
    (fun pk i t h => by obtain ⟨old, was, _, _, _, rn, _⟩ := htask i t h; rw [rn]; exact pk.noNotify i old was)
    (fun pk => pk.noPendingExecs)
    (fun pk i t h => by
      obtain ⟨old, was, _, _, _, _, ph | ⟨e, a, u', _, ht⟩⟩ := htask i t h
      · rw [ph]; exact pk.noExecPhase i old was
      · rw [ht]; nofun)
    (fun pk i t c a h => by
      obtain ⟨old, was, _, _, _, _, ph | ⟨e, a', u', _, ht⟩⟩ := htask i t h
      · rw [ph]; exact pk.noStarting i old c a was
      · rw [ht]; nofun)
    (fun pk i t e w h hw => by
      obtain ⟨old, was, _, _, _, _, ph | ⟨e', a', u', _, ht⟩⟩ := htask i t h
      · rw [ph] at hw; exact pk.waits i old e w was hw
      · rw [ht] at hw; cases hw; trivial)
    (fun pk t h => by
      obtain ⟨old, was, _, _, rs, rn, ph | ⟨e, a, u', _, ht⟩⟩ := htask pid1 t h
      · exact ⟨rs.trans (pk.pid1Settled old was).rseq, rn.trans (pk.pid1Settled old was).notify,
          ph ▸ (pk.pid1Settled old was).phase⟩
      · exact ⟨rs.trans (pk.pid1Settled old was).rseq, rn.trans (pk.pid1Settled old was).notify,
          by rw [ht]; trivial⟩)
    (fun pk => pk.sockets) (fun pk => ⟨pk.noKvm.files, pk.noKvm.vms⟩)
    (fun pk => pk.bssValid.of_sameSpace0 rfl
      (fun t h => let ⟨old, was, sp, _⟩ := htask pid1 t h; sp.trans (pk.bssValid.pid1Space old was))
      (Nat.le_refl _))

theorem wakeForSignal (P : Nat → Prop) (k : KernelData) (pid : ProcessId) (t : Tid) (sig : Nat) :
    AvoidRel P k (k.wakeForSignal pid t sig).1 := by
  have flag (base : KernelData) (tid : Tid) :
      AvoidRel P base (base.modifyTask tid fun task => { task with sharedSignalWake := true }) :=
    modifyTask P base tid _ (fun _ => rfl) (fun _ h => h) (fun _ h => h) (fun _ _ h => h)
      (fun _ h => h) (fun _ _ _ h => h _ _) (fun _ _ _ h hw => h _ _ hw) (fun _ _ s => ⟨s.rseq, s.notify, s.phase⟩)
  unfold KernelData.wakeForSignal
  dsimp only [Id.run, pure, bind]
  repeat' first
    | exact refl P _
    | exact flag _ _
    | (dsimp only; first
        | exact refl P _
        | exact flag _ _
        | (refine AvoidRel.trans ?_ (flag _ _); exact modifyProcess P _ _ _ (fun _ => rfl)))
    | split

theorem wakeForSignal_eq {P : Nat → Prop} {k woken : KernelData} {pid : ProcessId} {t : Tid}
    {sig : Nat} {recipient : Option Tid} (eq : k.wakeForSignal pid t sig = (woken, recipient)) :
    AvoidRel P k woken := by
  have h := wakeForSignal P k pid t sig
  rw [eq] at h
  exact h

theorem wakeForSignal_meta (k : KernelData) (pid : ProcessId) (t : Tid) (sig : Nat) :
    (k.wakeForSignal pid t sig).1.fileSystem.metadata = k.fileSystem.metadata := by
  unfold KernelData.wakeForSignal
  dsimp only [Id.run, pure, bind]
  repeat' first | rfl | split

theorem wakeForSignal_current (k : KernelData) (pid : ProcessId) (t : Tid) (sig : Nat) :
    (k.wakeForSignal pid t sig).1.current = k.current := by
  unfold KernelData.wakeForSignal
  dsimp only [Id.run, pure, bind]
  repeat' first | rfl | split

theorem mapTasks_samePhase (P : Nat → Prop) (k : KernelData) (f : Tid → Task → Task)
    (space : ∀ i t, (f i t).space = t.space)
    (sec : ∀ i t, (f i t).seccompFilters = t.seccompFilters)
    (rseq : ∀ i t, (f i t).rseq = t.rseq)
    (notify : ∀ i t, (f i t).rseqNotify = t.rseqNotify)
    (phase : ∀ i t, (f i t).phase = t.phase) :
    AvoidRel P k { k with tasks := k.tasks.map f } :=
  of_bss (fun _ => BssStep.of_tables rfl rfl rfl
      (fun i t h => by
        simp only [KernelData.task?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_map] at h
        obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.mp h
        exact ⟨o, by simpa [KernelData.task?, Std.TreeMap.get?_eq_getElem?] using ho, (space i o).symm⟩)
      (by
        simp only [KernelData.task?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_map]
        cases k.tasks[pid1]? <;> simp [space]))
    (fun pk => pk.defaultActions)
    (fun pk i t h => by
      simp only [KernelData.task?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_map] at h
      obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [sec]; exact pk.seccomp i o (by simpa [KernelData.task?, Std.TreeMap.get?_eq_getElem?] using ho))
    (fun pk i t h => by
      simp only [KernelData.task?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_map] at h
      obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [rseq]; exact pk.rseq i o (by simpa [KernelData.task?, Std.TreeMap.get?_eq_getElem?] using ho))
    (fun pk i t h => by
      simp only [KernelData.task?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_map] at h
      obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [notify]; exact pk.noNotify i o (by simpa [KernelData.task?, Std.TreeMap.get?_eq_getElem?] using ho))
    (fun pk => pk.noPendingExecs)
    (fun pk i t h => by
      simp only [KernelData.task?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_map] at h
      obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [phase]; exact pk.noExecPhase i o (by simpa [KernelData.task?, Std.TreeMap.get?_eq_getElem?] using ho))
    (fun pk i t c a h => by
      simp only [KernelData.task?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_map] at h
      obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [phase]; exact pk.noStarting i o c a (by simpa [KernelData.task?, Std.TreeMap.get?_eq_getElem?] using ho))
    (fun pk i t e w h hw => by
      simp only [KernelData.task?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_map] at h
      obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [phase] at hw; exact pk.waits i o e w (by simpa [KernelData.task?, Std.TreeMap.get?_eq_getElem?] using ho) hw)
    (fun pk t h => by
      simp only [KernelData.task?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_map] at h
      obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.mp h
      have s := pk.pid1Settled o (by simpa [KernelData.task?, Std.TreeMap.get?_eq_getElem?] using ho)
      exact ⟨(rseq pid1 o).trans s.rseq, (notify pid1 o).trans s.notify, (phase pid1 o) ▸ s.phase⟩)
    (fun pk => pk.sockets) (fun pk => ⟨pk.noKvm.files, pk.noKvm.vms⟩)
    (fun pk => pk.bssValid.of_sameSpace0 rfl (fun t h => by
      simp only [KernelData.task?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_map] at h
      obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.mp h
      exact (space pid1 o).trans (pk.bssValid.pid1Space o (by simpa [KernelData.task?, Std.TreeMap.get?_eq_getElem?] using ho)))
      (Nat.le_refl _))

theorem createRegular (P : Nat → Prop) (k : KernelData) (parent : FileId) (name : List UInt8)
    (md : FileMetadata) (file : FileId) :
    AvoidRel P k { k with fileSystem := k.fileSystem.createRegular parent name md file } := by
  have hsub : ∀ p ∈ (k.fileSystem.createRegular parent name md file).pages, p ∈ k.fileSystem.pages := by
    intro p mem
    unfold FileSystem.pages at mem ⊢
    simp only [List.mem_flatMap] at mem ⊢
    obtain ⟨⟨id, c⟩, hc, hp⟩ := mem
    have hget := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hc
    simp only [FileSystem.createRegular, FileSystem.modifyDirectory,
      Std.TreeMap.getElem?_insert] at hget
    split at hget
    · cases hget
      simp only [FileContents.pages, List.mem_map] at hp
      obtain ⟨⟨idx, q⟩, hq, _⟩ := hp
      have hidx := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hq
      simp at hidx
    · have hc' : k.fileSystem.contents[id]? = some c := by
        first | exact hget | simpa only [FileSystem.modifyDirectory] using hget
      exact ⟨(id, c), Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr hc', hp⟩
  exact of_bss (fun _ => fun alloc => BssFrame.of_pageFrame alloc (fun _ _ => rfl) rfl (fun _ _ _ _ => rfl)
      ⟨Nat.le_refl _, fun _ t h => ⟨t, h, rfl⟩, fun p mem => .inl (hsub p mem),
        fun _ sp found q _ hit => .inl ⟨sp, q, found, hit⟩, fun a _ pg => .inl ⟨a, pg⟩⟩)
    (fun pk => pk.defaultActions) (fun pk => pk.seccomp) (fun pk => pk.rseq)
    (fun pk => pk.noNotify) (fun pk => pk.noPendingExecs) (fun pk => pk.noExecPhase)
    (fun pk => pk.noStarting) (fun pk => pk.waits) (fun pk => pk.pid1Settled)
    (fun pk => pk.sockets) (fun pk => ⟨pk.noKvm.files, pk.noKvm.vms⟩)
    (fun pk => pk.bssValid.of_sameSpace0 rfl pk.bssValid.pid1Space (Nat.le_refl _))

private theorem retarget_loop {P : Nat → Prop} {initial : KernelData} {α : Type}
    (items : List α) (start : BitVec 64 × KernelData)
    (body : α → BitVec 64 × KernelData → Id (ForInStep (BitVec 64 × KernelData)))
    (init : AvoidRel P initial start.2 ∧ start.2.spaces = initial.spaces ∧
      start.2.fileSystem.metadata = initial.fileSystem.metadata)
    (each : ∀ x p, (AvoidRel P initial p.2 ∧ p.2.spaces = initial.spaces ∧
        p.2.fileSystem.metadata = initial.fileSystem.metadata) →
      match body x p with
      | .done k | .yield k => AvoidRel P initial k.2 ∧ k.2.spaces = initial.spaces ∧
        k.2.fileSystem.metadata = initial.fileSystem.metadata) :
    AvoidRel P initial (forIn items start body).2 ∧ (forIn items start body).2.spaces = initial.spaces ∧
      (forIn items start body).2.fileSystem.metadata = initial.fileSystem.metadata := by
  induction items generalizing start with
  | nil => exact init
  | cons x xs ih =>
    rw [List.forIn_cons]
    have next := each x start init
    cases tag : body x start with
    | done v => rw [tag] at next; exact next
    | yield v => rw [tag] at next; exact ih _ next

theorem retargetSignals (P : Nat → Prop) (k : KernelData) (tid : Tid) (t : Task) (mask : BitVec 64) :
    AvoidRel P k (k.retargetSignals tid t mask) ∧
    (k.retargetSignals tid t mask).spaces = k.spaces ∧
    (k.retargetSignals tid t mask).fileSystem.metadata = k.fileSystem.metadata := by
  unfold KernelData.retargetSignals
  dsimp only [Id.run, bind, pure]
  split
  · exact ⟨refl P _, rfl, rfl⟩
  · apply retarget_loop
    · exact ⟨refl P _, rfl, rfl⟩
    · intro x p kept
      obtain ⟨id, other⟩ := x
      obtain ⟨bits, kernel⟩ := p
      dsimp only
      by_cases noBits : (bits == 0) = true <;>
        simp only [noBits, ite_true, ite_false, Bool.false_eq_true] <;>
        first | exact kept |
        (by_cases wakes : (other.exitWork.isNone && bits &&& ~~~other.blockedSignals != 0) = true <;>
          simp only [wakes, ite_true, ite_false, Bool.false_eq_true] <;>
          first | exact kept | exact ⟨kept.1.trans (modifyTask P _ _ _ (fun _ => rfl)
            (fun _ h => h) (fun _ h => h) (fun _ _ h => h) (fun _ h => h)
            (fun _ _ _ h => h _ _) (fun _ _ _ h hw => h _ _ hw) (fun _ _ s => ⟨s.rseq, s.notify, s.phase⟩)), kept.2.1, kept.2.2⟩)

theorem beginThread (P : Nat → Prop) (k : KernelData) (tid : Tid) (t : Task)
    (status : ExitStatus) (pf : Bool) (hnotPid1 : tid ≠ pid1) :
    AvoidRel P k (Exit.beginThread k tid t status pf) ∧
    (Exit.beginThread k tid t status pf).spaces = k.spaces ∧
    (Exit.beginThread k tid t status pf).fileSystem.metadata = k.fileSystem.metadata := by
  unfold Exit.beginThread
  dsimp only [Id.run, bind, pure]
  split
  · exact ⟨refl P _, rfl, rfl⟩
  · have first := retargetSignals P k tid t (~~~t.blockedSignals)
    have hmt (base : KernelData) (store : Option (BitVec 64)) :
        AvoidRel P base (base.modifyTask tid fun task => Rseq.clear
          { task with phase := .exiting ⟨status, .cleanup, store, t.heldWait, pf⟩, pendingSignals := [] }) :=
      modifyTask P base tid _ (fun _ => rfl) (fun _ h => h) (fun _ _ => rfl) (fun _ _ _ => rfl)
        (fun _ _ => by nofun) (fun _ _ _ _ => by nofun) (fun _ _ _ _ hw => by cases hw)
        (fun h1 _ _ => (hnotPid1 h1).elim)
    repeat' first
      | exact ⟨first.1.trans (hmt _ _), first.2.1, first.2.2⟩
      | exact ⟨(first.1.trans (hmt _ _)).trans (modifyProcess P _ _ _ (fun _ => rfl)), first.2.1, first.2.2⟩
      | split

private theorem groupThreads (P : Nat → Prop) (k : KernelData) (threads : List (Tid × Task))
    (status : ExitStatus) (hnoPid1 : ∀ p ∈ threads, p.1 ≠ pid1) :
    AvoidRel P k (threads.foldl (fun k (id, task) => Exit.beginThread k id task status false) k) ∧
    (threads.foldl (fun k (id, task) => Exit.beginThread k id task status false) k).spaces = k.spaces ∧
    (threads.foldl (fun k (id, task) => Exit.beginThread k id task status false) k).fileSystem.metadata =
      k.fileSystem.metadata := by
  induction threads generalizing k with
  | nil => exact ⟨refl P _, rfl, rfl⟩
  | cons p tail ih =>
    have h1 := beginThread P k p.1 p.2 status false (hnoPid1 p List.mem_cons_self)
    have h2 := ih (Exit.beginThread k p.1 p.2 status false) (fun q hq => hnoPid1 q (List.mem_cons_of_mem _ hq))
    exact ⟨h1.1.trans h2.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

theorem commitGroup {P : Nat → Prop} {ctx last : Context} {pid : ProcessId} {status : ExitStatus}
    {members : List (Tid × Task)} (hnotInit : pid ≠ .namespaceInit)
    (hpid1Proc : ∀ t, ctx.kernel.task? pid1 = some t → t.process = .namespaceInit)
    (ran : ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.commitGroup) pid status).run ctx =
      .ok (members, last)) :
    members = ctx.kernel.threadsInOrder pid ∧
    AvoidRel P ctx.kernel last.kernel ∧
    last.kernel.spaces = ctx.kernel.spaces ∧
    last.kernel.fileSystem.metadata = ctx.kernel.fileSystem.metadata := by
  rw [Files.commit_group_eq] at ran
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at ran
  cases chosen : ctx.kernel.process? pid with
  | none => rw [chosen] at ran; contradiction
  | some group =>
    rw [chosen] at ran
    cases ran
    let mid0 : KernelData := { ctx.kernel with
        pendingExecs := ctx.kernel.pendingExecs.filter fun t _ =>
          !(ctx.kernel.task? t).any (fun (x : Task) => x.process == pid) }
    have hfilter : AvoidRel P ctx.kernel mid0 :=
      of_bss (fun _ => BssStep.of_tables rfl rfl rfl (fun _ t h => ⟨t, h, rfl⟩) rfl)
        (fun pk => pk.defaultActions) (fun pk => pk.seccomp) (fun pk => pk.rseq)
        (fun pk => pk.noNotify)
        (fun pk => Std.TreeMap.isEmpty_iff_forall_not_mem.mpr fun a ha =>
          Std.TreeMap.isEmpty_iff_forall_not_mem.mp pk.noPendingExecs a (Std.TreeMap.mem_filter.mp ha).1)
        (fun pk => pk.noExecPhase) (fun pk => pk.noStarting) (fun pk => pk.waits)
        (fun pk => pk.pid1Settled) (fun pk => pk.sockets) (fun pk => ⟨pk.noKvm.files, pk.noKvm.vms⟩)
        (fun pk => pk.bssValid.of_sameSpace0 rfl pk.bssValid.pid1Space (Nat.le_refl _))
    have hnoPid1 : ∀ p ∈ ctx.kernel.threadsInOrder pid, p.1 ≠ pid1 := by
      intro p hp heq
      unfold KernelData.threadsInOrder at hp
      obtain ⟨h1, h2⟩ := List.mem_filter.mp (List.mem_mergeSort.mp hp)
      have ht : ctx.kernel.task? p.1 = some p.2 := by
        simpa [KernelData.task?, Std.TreeMap.get?_eq_getElem?] using
          Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp h1
      have hpr : p.2.process = pid := beq_iff_eq.mp h2
      rw [heq] at ht
      exact hnotInit (hpr.symm.trans (hpid1Proc p.2 ht))
    let st : ExitStatus := group.groupExit.getD status
    let midK : KernelData := mid0.modifyProcess pid fun p => { p with groupExit := some st }
    have hmid : AvoidRel P ctx.kernel midK :=
      hfilter.trans (modifyProcess P mid0 pid (fun p => { p with groupExit := some st }) (fun _ => rfl))
    have hgrp := groupThreads P midK (ctx.kernel.threadsInOrder pid) st hnoPid1
    exact ⟨rfl, hmid.trans hgrp.1, hgrp.2.1, hgrp.2.2⟩

theorem exit_fatal {P : Nat → Prop} {ctx last : Context} {pid : ProcessId} {status : ExitStatus}
    {out : Outcome} (ready : Files.DeliveryReady ctx.kernel)
    (ran : (Exit.fatal pid status).run ctx = .ok (out, last)) :
    AvoidRel P ctx.kernel last.kernel ∧ last.kernel.spaces = ctx.kernel.spaces ∧
    last.kernel.fileSystem.metadata = ctx.kernel.fileSystem.metadata ∧ out = .exits := by
  have init := Option.map_eq_some_iff.mp ready.init
  obtain ⟨task, found, process⟩ := init
  have hnotInit : pid ≠ .namespaceInit := by
    rintro rfl
    unfold Exit.fatal at ran
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at ran
    rw [Files.check_init_exit_eq] at ran
    simp only [ready.root] at ran
    contradiction
  unfold Exit.fatal at ran
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at ran
  rw [Files.check_init_exit_eq] at ran
  cases allowed : pid.requireNotGlobalInit ctx.kernel.hostFacts.nestedPidNamespace with
  | error err => rw [allowed] at ran; contradiction
  | ok x =>
    cases x
    simp only [allowed, liftRequire, StateT.run_pure, pure_bind] at ran
    cases commit : ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.commitGroup) pid status).run ctx with
    | error err => rw [commit] at ran; contradiction
    | ok pair =>
      obtain ⟨members, mid⟩ := pair
      have hpid1Proc : ∀ t, ctx.kernel.task? pid1 = some t → t.process = .namespaceInit := fun t ht => by
        cases Option.some.inj (found.symm.trans ht); exact process
      obtain ⟨listed, hav, hsp, hmeta⟩ := commitGroup hnotInit hpid1Proc commit
      have less := ChildKept.fewer_threads found (fun eq => hnotInit (eq.symm.trans process))
      have noFast : (members.length == mid.kernel.tasks.size) = false := by
        rw [listed, ChildKept.commit_count commit]
        exact beq_eq_false_iff_ne.mpr (Nat.ne_of_lt less)
      rw [commit] at ran
      dsimp only [bind, Except.bind] at ran
      simp only [noFast, Bool.false_and, Bool.false_eq_true, ite_false] at ran
      cases ran
      exact ⟨hav.trans of_same, hsp, hmeta, rfl⟩

end AvoidRel

/-! ## Current-preserving `KCur` combinators (with `PrefixData`, `NoKvmDevice`, and `ReadyKept`) -/

/-- Auxiliary invariants preserved across every syscall step: no KVM device inode in the
filesystem and readiness for default signal delivery. -/
structure SideKept (k u : KernelData) : Prop where
  noKvm : NoKvmDevice k → NoKvmDevice u
  ready : ReadyKept k u

namespace SideKept

theorem refl (k : KernelData) : SideKept k k := ⟨id, ReadyKept.refl k⟩

theorem trans {a b c : KernelData} (ab : SideKept a b) (bc : SideKept b c) : SideKept a c :=
  ⟨fun h => bc.noKvm (ab.noKvm h), ab.ready.trans bc.ready⟩

theorem of_same {k u : KernelData}
    (hmeta : u.fileSystem.metadata = k.fileSystem.metadata := by rfl)
    (htasks : u.tasks = k.tasks := by rfl)
    (hprocs : u.processes = k.processes := by rfl)
    (hhost : u.hostFacts = k.hostFacts := by rfl) : SideKept k u :=
  ⟨NoKvmDevice.of_sameMetadata hmeta, ReadyKept.same htasks hprocs hhost⟩

theorem grow (k : KernelData) (id : AddressSpaceId) (start count perm kind) :
    SideKept k (StackGrowth.grow k id start count perm kind) :=
  ⟨NoKvmDevice.grow, by unfold StackGrowth.grow; split <;> exact ReadyKept.same⟩

theorem setTask {k : KernelData} {tid : Tid} {old : Task} (new : Task)
    (found : k.task? tid = some old) (group : new.process = old.process) :
    SideKept k (k.setTask tid new) :=
  ⟨id, fun ready => ⟨ready.root, by
    have h := ready.init
    rw [task?_setTask]
    split
    · rename_i heq; subst heq; rw [found] at h; simpa [group] using h
    · exact h, ready.actions⟩⟩

theorem copyToUser {k u : KernelData} {addr : Nat} {bytes : List UInt8}
    (hw : k.copyToUser addr bytes = some u) : SideKept k u :=
  ⟨NoKvmDevice.of_sameMetadata (NoKvmDevice.copyToUser_meta hw),
   (Handled.of_quiet (Quiet.copy hw)).ready⟩

end SideKept

namespace KCur

structure Action (P : Nat → Prop) (cur : Option Tid) {α : Type} (op : SysM α) : Prop where
  ok : ∀ {ctx next value}, PrefixData ctx.kernel → ctx.kernel.current = cur →
    op.run ctx = .ok (value, next) →
    next.kernel.current = cur ∧ AvoidRel P ctx.kernel next.kernel ∧
    Space0Layout ctx.kernel next.kernel ∧ SideKept ctx.kernel next.kernel
  grew : ∀ {ctx sp start count rem}, PrefixData ctx.kernel → ctx.kernel.current = cur →
    op.run ctx = .error (.input (.grewStack sp start count rem)) →
    ValidGrowthTarget ctx.kernel sp start count

structure From (P : Nat → Prop) (cur : Option Tid) (origin : KernelData) {α : Type} (op : SysM α) : Prop where
  ok : ∀ {ctx next value}, PrefixData origin → ctx.kernel.current = cur →
    AvoidRel P origin ctx.kernel → Space0Layout origin ctx.kernel →
    SideKept origin ctx.kernel →
    op.run ctx = .ok (value, next) →
    next.kernel.current = cur ∧ AvoidRel P origin next.kernel ∧
    Space0Layout origin next.kernel ∧ SideKept origin next.kernel
  grew : ∀ {ctx sp start count rem}, PrefixData origin → ctx.kernel.current = cur →
    AvoidRel P origin ctx.kernel → Space0Layout origin ctx.kernel →
    SideKept origin ctx.kernel →
    op.run ctx = .error (.input (.grewStack sp start count rem)) →
    ValidGrowthTarget origin sp start count

structure Yields (P : Nat → Prop) (cur : Option Tid) {α : Type} (op : SysM α) (post : α → Prop) : Prop where
  ok : ∀ {ctx next value}, PrefixData ctx.kernel → ctx.kernel.current = cur →
    op.run ctx = .ok (value, next) →
    next.kernel.current = cur ∧ AvoidRel P ctx.kernel next.kernel ∧
    Space0Layout ctx.kernel next.kernel ∧ SideKept ctx.kernel next.kernel ∧ post value
  grew : ∀ {ctx sp start count rem}, PrefixData ctx.kernel → ctx.kernel.current = cur →
    op.run ctx = .error (.input (.grewStack sp start count rem)) →
    ValidGrowthTarget ctx.kernel sp start count

structure Ends (P : Nat → Prop) (cur : Option Tid) (origin : KernelData) (op : SysM Outcome) : Prop where
  ok : ∀ {ctx next out}, PrefixData origin → ctx.kernel.current = cur →
    AvoidRel P origin ctx.kernel → Space0Layout origin ctx.kernel →
    SideKept origin ctx.kernel →
    op.run ctx = .ok (out, next) →
    AvoidRel P origin next.kernel ∧ Space0Layout origin next.kernel ∧
    SideKept origin next.kernel ∧ Walk.NoRestore out
  grew : ∀ {ctx sp start count rem}, PrefixData origin → ctx.kernel.current = cur →
    AvoidRel P origin ctx.kernel → Space0Layout origin ctx.kernel →
    SideKept origin ctx.kernel →
    op.run ctx = .error (.input (.grewStack sp start count rem)) →
    ValidGrowthTarget origin sp start count

private theorem currentSpace_ne_zero {k : KernelData} {cur : Option Tid} {sid : AddressSpaceId}
    (pk : PrefixData k) (hcur : k.current = cur) (hpeer : cur ≠ some pid1)
    (htask : ∃ t, k.currentTask? = some t ∧ t.space = sid) : sid ≠ ⟨0⟩ := by
  obtain ⟨t, ht, rfl⟩ := htask
  unfold KernelData.currentTask? at ht
  rw [hcur] at ht
  cases cur with
  | none => cases ht
  | some tid =>
    have hne : tid ≠ pid1 := fun e => hpeer (congrArg some e)
    exact (pk.peerPages.2.peers tid t hne ht).1

namespace Action

theorem of_kwalk {P : Nat → Prop} {cur : Option Tid} {α : Type} {op : SysM α}
    (ha : KWalk.Action P op)
    (hcur : ∀ {ctx next v}, op.run ctx = .ok (v, next) → next.kernel.current = ctx.kernel.current)
    (hside : ∀ {ctx next v}, op.run ctx = .ok (v, next) → SideKept ctx.kernel next.kernel) :
    Action P cur op :=
  ⟨fun _ hc ran => let r := ha.ok ran; ⟨(hcur ran).trans hc, r.1, r.2, hside ran⟩,
   fun pk _ ran => ha.grew ran pk⟩

theorem ret (P : Nat → Prop) (cur : Option Tid) {α : Type} (x : α) : Action P cur (pure x : SysM α) :=
  of_kwalk (KWalk.Action.ret P x) (by rintro _ _ _ ⟨⟩; rfl) (by rintro _ _ _ ⟨⟩; exact .refl _)

theorem stop (P : Nat → Prop) (cur : Option Tid) {α : Type} (err : Stop)
    (hne : ∀ sp start count rem, err ≠ .input (.grewStack sp start count rem)) :
    Action P cur (throw err : SysM α) :=
  of_kwalk (KWalk.Action.stop P err hne) (by rintro _ _ _ ⟨⟩) (by rintro _ _ _ ⟨⟩)

theorem bind {P : Nat → Prop} {cur : Option Tid} {α β : Type} {a : SysM α} {f : α → SysM β}
    (ha : Action P cur a) (hf : ∀ x, Action P cur (f x)) : Action P cur (a >>= f) :=
  ⟨fun pk hc ran => by
    obtain ⟨x, mid, r1, r2⟩ := run_bind_ok ran
    have m1 := ha.ok pk hc r1
    have m2 := (hf x).ok (m1.2.1.prefixData pk) m1.1 r2
    exact ⟨m2.1, m1.2.1.trans m2.2.1, m1.2.2.1.trans m2.2.2.1, m1.2.2.2.trans m2.2.2.2⟩,
   fun pk hc ran => by
    rcases KWalk.run_bind_error ran with r1 | ⟨x, mid, r1, r2⟩
    · exact ha.grew pk hc r1
    · have m1 := ha.ok pk hc r1
      exact ((hf x).grew (m1.2.1.prefixData pk) m1.1 r2).pullback m1.2.2.1 pk⟩

theorem branch {P : Nat → Prop} {cur : Option Tid} {α : Type} (c : Prop) [Decidable c]
    (yes no : SysM α) (hl : Action P cur yes) (hr : Action P cur no) :
    Action P cur (if c then yes else no) := by split <;> assumption

theorem loop {P : Nat → Prop} {cur : Option Tid} {α β : Type} (items : List α) (init : β)
    (f : α → β → SysM (ForInStep β)) (each : ∀ x b, Action P cur (f x b)) :
    Action P cur (forIn items init f) := by
  induction items generalizing init with
  | nil => simp only [List.forIn_nil]; exact ret P cur init
  | cons x xs ih =>
    rw [List.forIn_cons]
    refine bind (each x init) (fun step => ?_)
    cases step with
    | done b => exact ret P cur b
    | yield b => exact ih b

theorem update {P : Nat → Prop} {cur : Option Tid} (f : KernelData → KernelData)
    (hcur : ∀ k, (f k).current = k.current)
    (hav : ∀ k, PrefixData k → k.current = cur → AvoidRel P k (f k))
    (hlay : ∀ k, PrefixData k → k.current = cur → Space0Layout k (f k))
    (hside : ∀ k, SideKept k (f k)) :
    Action P cur (modifyKernel f) :=
  ⟨fun pk hc ran => by
    cases ran
    exact ⟨(hcur _).trans hc, hav _ pk hc, hlay _ pk hc, hside _⟩,
   fun _ _ h => by unfold modifyKernel at h; cases h⟩

theorem getState (P : Nat → Prop) (cur : Option Tid) : Action P cur (get : SysM Context) :=
  of_kwalk (KWalk.Action.getState P) (by rintro _ _ _ ⟨⟩; rfl) (by rintro _ _ _ ⟨⟩; exact .refl _)

theorem answer (P : Nat → Prop) (cur : Option Tid) : Action P cur readAnswer :=
  of_kwalk (KWalk.Action.answer P) (fun ran => by rw [Walk.Reads.answer ran])
    (fun ran => by rw [Walk.Reads.answer ran]; exact .refl _)

theorem current (P : Nat → Prop) (cur : Option Tid) : Action P cur getCurrent :=
  of_kwalk (KWalk.Action.current P) (fun ran => by rw [(run_getCurrent ran).1])
    (fun ran => by rw [(run_getCurrent ran).1]; exact .refl _)

theorem task (P : Nat → Prop) (cur : Option Tid) : Action P cur getCurrentTask :=
  of_kwalk (KWalk.Action.task P) (fun ran => by rw [(run_getCurrentTask ran).1])
    (fun ran => by rw [(run_getCurrentTask ran).1]; exact .refl _)

theorem space (P : Nat → Prop) (cur : Option Tid) : Action P cur getAddressSpace :=
  of_kwalk (KWalk.Action.space P) (fun ran => by rw [Walk.Reads.space ran])
    (fun ran => by rw [Walk.Reads.space ran]; exact .refl _)

theorem process (P : Nat → Prop) (cur : Option Tid) : Action P cur getProcess :=
  of_kwalk (KWalk.Action.process P) (fun ran => by rw [Execs.reads_getProcess ran])
    (fun ran => by rw [Execs.reads_getProcess ran]; exact .refl _)

theorem table (P : Nat → Prop) (cur : Option Tid) : Action P cur getFileTable :=
  of_kwalk (KWalk.Action.table P) (fun ran => by rw [Walk.Reads.table ran])
    (fun ran => by rw [Walk.Reads.table ran]; exact .refl _)

theorem fsContext (P : Nat → Prop) (cur : Option Tid) : Action P cur getFsContext :=
  of_kwalk (KWalk.Action.fsContext P) (fun ran => by rw [Execs.reads_getFsContext ran])
    (fun ran => by rw [Execs.reads_getFsContext ran]; exact .refl _)

theorem entry (P : Nat → Prop) (cur : Option Tid) : Action P cur getSyscallEntry :=
  of_kwalk (KWalk.Action.entry P)
    (fun ran => by
      unfold getSyscallEntry at ran
      obtain ⟨t, mid, r1, r2⟩ := run_bind_ok ran
      have eq1 := (run_getCurrentTask r1).1
      cases hph : t.phase <;> rw [hph] at r2 <;> cases r2
      rw [eq1])
    (fun ran => by
      unfold getSyscallEntry at ran
      obtain ⟨t, mid, r1, r2⟩ := run_bind_ok ran
      have eq1 := (run_getCurrentTask r1).1
      cases hph : t.phase <;> rw [hph] at r2 <;> cases r2
      rw [eq1]; exact .refl _)

theorem succeeds (P : Nat → Prop) (cur : Option Tid) (e : Errno) : Action P cur (readSucceedsOr e) :=
  of_kwalk (KWalk.Action.succeeds P e) (fun ran => by rw [Walk.Reads.succeeds e ran])
    (fun ran => by rw [Walk.Reads.succeeds e ran]; exact .refl _)

theorem errors (P : Nat → Prop) (cur : Option Tid) (es : List Errno) : Action P cur (readErrorAnswer? es) :=
  of_kwalk (KWalk.Action.errors P es) (fun ran => by rw [Walk.Reads.errors es ran])
    (fun ran => by rw [Walk.Reads.errors es ran]; exact .refl _)

theorem required (P : Nat → Prop) (cur : Option Tid) {α : Type} (r : Recorded α) (fact : MissingFact) :
    Action P cur (r.require fact) :=
  of_kwalk (KWalk.Action.required P r fact) (fun ran => by rw [Walk.Reads.require r fact ran])
    (fun ran => by rw [Walk.Reads.require r fact ran]; exact .refl _)

theorem checkUserAccess (P : Nat → Prop) (cur : Option Tid) (acc : AddressSpace.Access) (addr len : Nat) :
    Action P cur (LinuxUser.Syscalls.checkUserAccess acc addr len) :=
  of_kwalk (KWalk.Action.checkUserAccess P acc addr len)
    (fun ran => by rw [Walk.Reads.access acc addr len ran])
    (fun ran => by rw [Walk.Reads.access acc addr len ran]; exact .refl _)

theorem checkUserString (P : Nat → Prop) (cur : Option Tid) (addr len : Nat) :
    Action P cur (LinuxUser.Syscalls.checkUserString addr len) :=
  of_kwalk (KWalk.Action.checkUserString P addr len)
    (fun ran => by rw [Execs.reads_checkUserString addr len ran])
    (fun ran => by rw [Execs.reads_checkUserString addr len ran]; exact .refl _)

theorem failStore (P : Nat → Prop) (cur : Option Tid) (addr : BitVec 64) (n : Nat) :
    Action P cur (LinuxUser.Syscalls.failStore addr n) :=
  of_kwalk (KWalk.Action.failStore P addr n)
    (by rintro ctx _ _ ⟨⟩; exact (Quiet.failedStore ctx.kernel _ _).current)
    (by rintro ctx _ _ ⟨⟩
        exact ⟨NoKvmDevice.of_sameMetadata (NoKvmDevice.failedStore_meta ctx.kernel _ _),
          (Handled.of_quiet (Quiet.failedStore ctx.kernel _ _)).ready⟩)

theorem setTime (P : Nat → Prop) (cur : Option Tid) (t : TimeState) :
    Action P cur (LinuxUser.Syscalls.setTime t) :=
  of_kwalk (KWalk.Action.setTime P t) (by rintro _ _ _ ⟨⟩; rfl) (by rintro _ _ _ ⟨⟩; exact SideKept.of_same)

theorem modifyCurrentTask (P : Nat → Prop) (cur : Option Tid) (f : Task → Task)
    (space : ∀ t, (f t).space = t.space)
    (sec : ∀ t, t.seccompFilters = [] → (f t).seccompFilters = [])
    (rseq : ∀ t, t.rseq = none → (f t).rseq = none)
    (notify : ∀ t, t.rseq = none → t.rseqNotify = false → (f t).rseqNotify = false)
    (noExec : ∀ t, t.phase ≠ .exec → (f t).phase ≠ .exec)
    (noStart : ∀ t c a, (∀ c' a', t.phase ≠ .starting c' a') → (f t).phase ≠ .starting c a)
    (waits : ∀ t e w, (∀ e' w', t.phase = .blocked e' w' → GateWait w') →
      (f t).phase = .blocked e w → GateWait w)
    (settled : ∀ t, Pid1Settled t → Pid1Settled (f t))
    (group : ∀ t, (f t).process = t.process := by exact fun _ => rfl) :
    Action P cur (LinuxUser.Syscalls.modifyCurrentTask f) :=
  of_kwalk (KWalk.Action.modifyCurrentTask P f space sec rseq notify noExec noStart waits settled)
    (fun ran => by obtain ⟨_, _, _, _, hk⟩ := run_modifyCurrentTask ran; rw [hk]; rfl)
    (fun ran => by
      obtain ⟨tid, t, _, found, hk⟩ := run_modifyCurrentTask ran
      rw [hk]; exact SideKept.setTask (f t) found (group t))

theorem modifyPeerTask (P : Nat → Prop) {cur : Option Tid} (hpeer : cur ≠ some pid1) (f : Task → Task)
    (space : ∀ t, (f t).space = t.space)
    (sec : ∀ t, t.seccompFilters = [] → (f t).seccompFilters = [])
    (rseq : ∀ t, t.rseq = none → (f t).rseq = none)
    (notify : ∀ t, t.rseq = none → t.rseqNotify = false → (f t).rseqNotify = false)
    (noExec : ∀ t, t.phase ≠ .exec → (f t).phase ≠ .exec)
    (noStart : ∀ t c a, (∀ c' a', t.phase ≠ .starting c' a') → (f t).phase ≠ .starting c a)
    (waits : ∀ t e w, (∀ e' w', t.phase = .blocked e' w' → GateWait w') →
      (f t).phase = .blocked e w → GateWait w)
    (group : ∀ t, (f t).process = t.process := by exact fun _ => rfl) :
    Action P cur (LinuxUser.Syscalls.modifyCurrentTask f) :=
  ⟨fun _ hc ran => by
    obtain ⟨tid, t, hcur, found, hk⟩ := run_modifyCurrentTask ran
    have hne : tid ≠ pid1 := fun e => hpeer (hc.symm.trans (hcur.trans (congrArg some e)))
    rw [hk]
    refine ⟨hc, AvoidRel.setTask P _ tid (f t) found (space t) (sec t) (rseq t) (notify t)
      (noExec t) (noStart t) (waits t) (fun h1 _ => (hne h1).elim),
      Space0Layout.of_sameSpace0 rfl, SideKept.setTask (f t) found (group t)⟩,
   fun _ _ ran => by
    unfold LinuxUser.Syscalls.modifyCurrentTask getCurrent getCurrentTask modifyKernel setKernel at ran
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at ran
    split at ran
    · simp only [StateT.run_pure, pure_bind] at ran
      split at ran
      · simp only [StateT.run_pure, StateT.run_modify, pure_bind] at ran; cases ran
      · cases ran
    · cases ran⟩

theorem modifyCurrentTask_fields (P : Nat → Prop) (cur : Option Tid) (f : Task → Task)
    (space : ∀ t, (f t).space = t.space)
    (phase : ∀ t, (f t).phase = t.phase)
    (sec : ∀ t, (f t).seccompFilters = t.seccompFilters := by exact fun _ => rfl)
    (rseq : ∀ t, (f t).rseq = t.rseq := by exact fun _ => rfl)
    (notify : ∀ t, (f t).rseqNotify = t.rseqNotify := by exact fun _ => rfl)
    (group : ∀ t, (f t).process = t.process := by exact fun _ => rfl) :
    Action P cur (LinuxUser.Syscalls.modifyCurrentTask f) :=
  modifyCurrentTask P cur f space
    (fun t h => (sec t).trans h) (fun t h => (rseq t).trans h)
    (fun t _ h => (notify t).trans h) (fun t h => (phase t).symm ▸ h)
    (fun t c a h => (phase t).symm ▸ h c a)
    (fun t e w h hw => h e w ((phase t) ▸ hw))
    (fun t s => ⟨(rseq t).trans s.rseq, (notify t).trans s.notify, (phase t).symm ▸ s.phase⟩)
    group

theorem modifyProcess (P : Nat → Prop) (cur : Option Tid) (pid : ProcessId) (f : Process → Process)
    (actions : ∀ p, (f p).signalActions = p.signalActions) :
    Action P cur (modifyKernel fun k => k.modifyProcess pid f) :=
  update _ (fun _ => rfl) (fun k _ _ => AvoidRel.modifyProcess P k pid f actions)
    (fun _ _ _ => Space0Layout.of_sameSpace0 rfl)
    (fun k => ⟨id, ReadyKept.modifyProcess k pid f actions⟩)

theorem discarded {P : Nat → Prop} {cur : Option Tid} {α : Type} {op : SysM α}
    (ha : Action P cur op) : Action P cur (discard op) :=
  ⟨fun pk hc ran => by
    have hmap : ((fun _ => ()) <$> op).run _ = .ok (_, _) := ran
    rw [StateT.run_map] at hmap
    cases inner : op.run _ with
    | error _ => rw [inner] at hmap; cases hmap
    | ok pair => rw [inner] at hmap; cases hmap; exact ha.ok pk hc inner,
   fun pk hc ran => by
    have hmap : ((fun _ => ()) <$> op).run _ = .error _ := ran
    rw [StateT.run_map] at hmap
    cases inner : op.run _ with
    | error _ => rw [inner] at hmap; cases hmap; exact ha.grew pk hc inner
    | ok pair => rw [inner] at hmap; cases hmap⟩

end Action

namespace From

theorem of_action {P : Nat → Prop} {cur : Option Tid} {k : KernelData} {α : Type} {op : SysM α}
    (ha : Action P cur op) : From P cur k op :=
  ⟨fun pk0 hc hav hlay hside ran =>
    let r := ha.ok (hav.prefixData pk0) hc ran
    ⟨r.1, hav.trans r.2.1, hlay.trans r.2.2.1, hside.trans r.2.2.2⟩,
   fun pk0 hc hav hlay _ ran => (ha.grew (hav.prefixData pk0) hc ran).pullback hlay pk0⟩

theorem seq {P : Nat → Prop} {cur : Option Tid} {k : KernelData} {α β : Type} {op : SysM α}
    {f : α → SysM β} (h1 : From P cur k op) (h2 : ∀ x, From P cur k (f x)) :
    From P cur k (op >>= f) :=
  ⟨fun pk0 hc hav hlay hside ran => by
    obtain ⟨x, mid, r1, r2⟩ := run_bind_ok ran
    have m := h1.ok pk0 hc hav hlay hside r1
    exact (h2 x).ok pk0 m.1 m.2.1 m.2.2.1 m.2.2.2 r2,
   fun pk0 hc hav hlay hside ran => by
    rcases KWalk.run_bind_error ran with r1 | ⟨x, mid, r1, r2⟩
    · exact h1.grew pk0 hc hav hlay hside r1
    · have m := h1.ok pk0 hc hav hlay hside r1
      exact (h2 x).grew pk0 m.1 m.2.1 m.2.2.1 m.2.2.2 r2⟩

theorem getContext {P : Nat → Prop} {cur : Option Tid} {k : KernelData} {α : Type}
    (f : Context → SysM α)
    (next : ∀ ctx, PrefixData k → ctx.kernel.current = cur →
      AvoidRel P k ctx.kernel → Space0Layout k ctx.kernel →
      SideKept k ctx.kernel → From P cur k (f ctx)) :
    From P cur k (get >>= f) :=
  ⟨fun pk0 hc hav hlay hside ran => (next _ pk0 hc hav hlay hside).ok pk0 hc hav hlay hside
      (by simpa only [StateT.run_bind, StateT.run_get, pure_bind] using ran),
   fun pk0 hc hav hlay hside ran => (next _ pk0 hc hav hlay hside).grew pk0 hc hav hlay hside
      (by simpa only [StateT.run_bind, StateT.run_get, pure_bind] using ran)⟩

theorem getPeerTask {P : Nat → Prop} {cur : Option Tid} {origin : KernelData} {α : Type}
    (hpeer : cur ≠ some pid1) {f : Task → SysM α}
    (rest : ∀ t, t.space ≠ ⟨0⟩ → From P cur origin (f t)) :
    From P cur origin (getCurrentTask >>= f) :=
  ⟨fun pk0 hc hav hlay hside ran => by
    obtain ⟨t, mid, got, tail⟩ := run_bind_ok ran
    obtain ⟨same, hct⟩ := run_getCurrentTask got
    rw [same] at tail
    have hsp := currentSpace_ne_zero (hav.prefixData pk0) hc hpeer ⟨t, hct, rfl⟩
    exact (rest t hsp).ok pk0 hc hav hlay hside tail,
   fun pk0 hc hav hlay hside ran => by
    rcases KWalk.run_bind_error ran with h1 | ⟨t, mid, got, tail⟩
    · exact ((Action.task P cur).grew (hav.prefixData pk0) hc h1).pullback hlay pk0
    · obtain ⟨same, hct⟩ := run_getCurrentTask got
      rw [same] at tail
      have hsp := currentSpace_ne_zero (hav.prefixData pk0) hc hpeer ⟨t, hct, rfl⟩
      exact (rest t hsp).grew pk0 hc hav hlay hside tail⟩

theorem set {P : Nat → Prop} {cur : Option Tid} {k u : KernelData}
    (hcur : u.current = cur) (hav : AvoidRel P k u) (hlay : Space0Layout k u)
    (hside : SideKept k u) :
    From P cur k (setKernel u) :=
  ⟨fun _ _ _ _ _ ran => by cases ran; exact ⟨hcur, hav, hlay, hside⟩,
   fun _ _ _ _ _ h => by unfold setKernel at h; simp only [StateT.run_modify] at h; cases h⟩

theorem effect {P : Nat → Prop} {cur : Option Tid} {k : KernelData}
    (e : LinuxUser.Syscalls.Effect)
    (hcur : e.kernel.current = cur) (hav : AvoidRel P k e.kernel) (hlay : Space0Layout k e.kernel)
    (hside : SideKept k e.kernel) :
    From P cur k (applyEffect e) :=
  ⟨fun _ _ _ _ _ ran => by cases ran; exact ⟨hcur, hav, hlay, hside⟩,
   fun _ _ _ _ _ h => by unfold applyEffect at h; cases h⟩

theorem branch {P : Nat → Prop} {cur : Option Tid} {k : KernelData} {α : Type}
    (c : Prop) [Decidable c] (yes no : SysM α)
    (hl : From P cur k yes) (hr : From P cur k no) : From P cur k (if c then yes else no) := by
  split <;> assumption

theorem action {P : Nat → Prop} {cur : Option Tid} {α : Type} {op : SysM α}
    (h : ∀ k, From P cur k op) : Action P cur op :=
  ⟨fun pk hc ran => (h _).ok pk hc (.refl P _) (.refl _) (.refl _) ran,
   fun pk hc ran => (h _).grew pk hc (.refl P _) (.refl _) (.refl _) ran⟩

end From

namespace Yields

theorem of_action {P : Nat → Prop} {cur : Option Tid} {α : Type} {op : SysM α}
    (ha : Action P cur op) : Yields P cur op (fun _ => True) :=
  ⟨fun pk hc ran => let r := ha.ok pk hc ran; ⟨r.1, r.2.1, r.2.2.1, r.2.2.2, trivial⟩, ha.grew⟩

theorem bind {P : Nat → Prop} {cur : Option Tid} {α β : Type} {a : SysM α} {f : α → SysM β}
    {post : β → Prop} (ha : Action P cur a) (hf : ∀ x, Yields P cur (f x) post) :
    Yields P cur (a >>= f) post :=
  ⟨fun pk hc ran => by
    obtain ⟨x, mid, r1, r2⟩ := run_bind_ok ran
    have m1 := ha.ok pk hc r1
    have m2 := (hf x).ok (m1.2.1.prefixData pk) m1.1 r2
    exact ⟨m2.1, m1.2.1.trans m2.2.1, m1.2.2.1.trans m2.2.2.1,
      m1.2.2.2.trans m2.2.2.2.1, m2.2.2.2.2⟩,
   fun pk hc ran => by
    rcases KWalk.run_bind_error ran with r1 | ⟨x, mid, r1, r2⟩
    · exact ha.grew pk hc r1
    · have m1 := ha.ok pk hc r1
      exact ((hf x).grew (m1.2.1.prefixData pk) m1.1 r2).pullback m1.2.2.1 pk⟩

theorem bind_post {P : Nat → Prop} {cur : Option Tid} {α β : Type} {a : SysM α} {f : α → SysM β}
    {pa : α → Prop} {pb : β → Prop}
    (ha : Yields P cur a pa) (hf : ∀ x, pa x → Yields P cur (f x) pb) :
    Yields P cur (a >>= f) pb :=
  ⟨fun pk hc ran => by
    obtain ⟨x, mid, r1, r2⟩ := run_bind_ok ran
    have m1 := ha.ok pk hc r1
    have m2 := (hf x m1.2.2.2.2).ok (m1.2.1.prefixData pk) m1.1 r2
    exact ⟨m2.1, m1.2.1.trans m2.2.1, m1.2.2.1.trans m2.2.2.1,
      m1.2.2.2.1.trans m2.2.2.2.1, m2.2.2.2.2⟩,
   fun pk hc ran => by
    rcases KWalk.run_bind_error ran with r1 | ⟨x, mid, r1, r2⟩
    · exact ha.grew pk hc r1
    · have m1 := ha.ok pk hc r1
      exact ((hf x m1.2.2.2.2).grew (m1.2.1.prefixData pk) m1.1 r2).pullback m1.2.2.1 pk⟩

theorem ret {P : Nat → Prop} {cur : Option Tid} {α : Type} (x : α) {post : α → Prop} (hx : post x) :
    Yields P cur (pure x : SysM α) post :=
  ⟨by rintro _ _ _ _ hc ⟨⟩; exact ⟨hc, .refl P _, .refl _, .refl _, hx⟩, by rintro _ _ _ _ _ _ _ ⟨⟩⟩

theorem stop {P : Nat → Prop} {cur : Option Tid} {α : Type} (err : Stop) {post : α → Prop}
    (hne : ∀ sp start count rem, err ≠ .input (.grewStack sp start count rem)) :
    Yields P cur (throw err : SysM α) post :=
  ⟨by rintro _ _ _ _ _ ⟨⟩, fun _ _ h => by cases h; exact absurd rfl (hne _ _ _ _)⟩

theorem branch {P : Nat → Prop} {cur : Option Tid} {α : Type} (c : Prop) [Decidable c]
    (yes no : SysM α) {post : α → Prop}
    (hl : Yields P cur yes post) (hr : Yields P cur no post) :
    Yields P cur (if c then yes else no) post := by split <;> assumption

theorem loop {P : Nat → Prop} {cur : Option Tid} {α β : Type} (inv : β → Prop)
    (items : List α) (init : β) (f : α → β → SysM (ForInStep β))
    (start : inv init) (each : ∀ x b, inv b → Yields P cur (f x b) (fun s => inv s.value)) :
    Yields P cur (forIn items init f) inv := by
  induction items generalizing init with
  | nil => simp only [List.forIn_nil]; exact ret init start
  | cons x xs ih =>
    rw [List.forIn_cons]
    refine bind_post (each x init start) (fun step kept => ?_)
    cases step with
    | done b => exact ret b kept
    | yield b => exact ih b kept

theorem range {P : Nat → Prop} {cur : Option Tid} {β : Type} (inv : β → Prop)
    (r : Std.Legacy.Range) (init : β) (f : Nat → β → SysM (ForInStep β))
    (start : inv init) (each : ∀ x b, inv b → Yields P cur (f x b) (fun s => inv s.value)) :
    Yields P cur (forIn r init f) inv := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact loop inv _ init f start each

theorem returning {P : Nat → Prop} {cur : Option Tid} {body : RawArguments → SysM (BitVec 64)}
    (raw : RawArguments) (ha : Action P cur (body raw)) :
    Yields P cur (Handler.returning body raw) Walk.NoRestore :=
  ⟨fun pk hc ran => by
    unfold Handler.returning at ran
    rw [StateT.run_map] at ran
    cases h1 : (body raw).run _ with
    | error e => rw [h1] at ran; cases ran
    | ok pair =>
      rw [h1] at ran; cases ran
      have r := ha.ok pk hc h1
      exact ⟨r.1, r.2.1, r.2.2.1, r.2.2.2, fun _ _ => nofun, fun _ _ => nofun⟩,
   fun pk hc ran => by
    unfold Handler.returning at ran
    rw [StateT.run_map] at ran
    cases h1 : (body raw).run _ with
    | error e => rw [h1] at ran; cases ran; exact ha.grew pk hc h1
    | ok pair => rw [h1] at ran; cases ran⟩

theorem blocking (P : Nat → Prop) (cur : Option Tid) (w : Wait) (hg : GateWait w) :
    Yields P cur (block w) Walk.NoRestore := by
  unfold block
  refine bind (Action.entry P cur) (fun entry => ?_)
  refine bind (Action.modifyCurrentTask P cur (fun task => { task with phase := .blocked entry w })
    (fun _ => rfl) (fun _ h => h) (fun _ h => h) (fun _ _ h => h)
    (fun _ _ => by nofun) (fun _ _ _ _ => by nofun)
    (fun _ _ _ _ hw => by cases hw; exact hg)
    (fun _ s0 => ⟨s0.rseq, s0.notify, trivial⟩)) (fun _ => ?_)
  exact ret Outcome.blocked ⟨fun _ _ => nofun, fun _ _ => nofun⟩

end Yields

namespace Ends

theorem seq {P : Nat → Prop} {cur : Option Tid} {k : KernelData} {α : Type} {op : SysM α}
    {f : α → SysM Outcome} (h1 : From P cur k op) (h2 : ∀ x, Ends P cur k (f x)) :
    Ends P cur k (op >>= f) :=
  ⟨fun pk0 hc hav hlay hside ran => by
    obtain ⟨x, mid, r1, r2⟩ := run_bind_ok ran
    have m := h1.ok pk0 hc hav hlay hside r1
    exact (h2 x).ok pk0 m.1 m.2.1 m.2.2.1 m.2.2.2 r2,
   fun pk0 hc hav hlay hside ran => by
    rcases KWalk.run_bind_error ran with r1 | ⟨x, mid, r1, r2⟩
    · exact h1.grew pk0 hc hav hlay hside r1
    · have m := h1.ok pk0 hc hav hlay hside r1
      exact (h2 x).grew pk0 m.1 m.2.1 m.2.2.1 m.2.2.2 r2⟩

theorem getContext {P : Nat → Prop} {cur : Option Tid} {k : KernelData}
    (f : Context → SysM Outcome)
    (next : ∀ ctx, PrefixData k → ctx.kernel.current = cur →
      AvoidRel P k ctx.kernel → Space0Layout k ctx.kernel →
      SideKept k ctx.kernel → Ends P cur k (f ctx)) :
    Ends P cur k (get >>= f) :=
  ⟨fun pk0 hc hav hlay hside ran => (next _ pk0 hc hav hlay hside).ok pk0 hc hav hlay hside
      (by simpa only [StateT.run_bind, StateT.run_get, pure_bind] using ran),
   fun pk0 hc hav hlay hside ran => (next _ pk0 hc hav hlay hside).grew pk0 hc hav hlay hside
      (by simpa only [StateT.run_bind, StateT.run_get, pure_bind] using ran)⟩

theorem of_yields {P : Nat → Prop} {cur : Option Tid} {k : KernelData} {op : SysM Outcome}
    (hy : Yields P cur op Walk.NoRestore) : Ends P cur k op :=
  ⟨fun pk0 hc hav hlay hside ran =>
    let r := hy.ok (hav.prefixData pk0) hc ran
    ⟨hav.trans r.2.1, hlay.trans r.2.2.1, hside.trans r.2.2.2.1, r.2.2.2.2⟩,
   fun pk0 hc hav hlay _ ran => (hy.grew (hav.prefixData pk0) hc ran).pullback hlay pk0⟩

theorem returns (P : Nat → Prop) (cur : Option Tid) {k : KernelData} (v : BitVec 64) :
    Ends P cur k (pure (Outcome.returns v) : SysM Outcome) :=
  of_yields (Yields.ret (Outcome.returns v) ⟨fun _ _ => nofun, fun _ _ => nofun⟩)

theorem exits (P : Nat → Prop) (cur : Option Tid) {k : KernelData} :
    Ends P cur k (pure Outcome.exits : SysM Outcome) :=
  of_yields (Yields.ret Outcome.exits ⟨fun _ _ => nofun, fun _ _ => nofun⟩)

theorem stop (P : Nat → Prop) (cur : Option Tid) {k : KernelData} (err : Stop)
    (hne : ∀ sp start count rem, err ≠ .input (.grewStack sp start count rem)) :
    Ends P cur k (throw err : SysM Outcome) :=
  of_yields (Yields.stop err hne)

theorem blocking (P : Nat → Prop) (cur : Option Tid) {k : KernelData} (w : Wait) (hg : GateWait w) :
    Ends P cur k (block w) :=
  of_yields (Yields.blocking P cur w hg)

theorem branch {P : Nat → Prop} {cur : Option Tid} {k : KernelData} (c : Prop) [Decidable c]
    (yes no : SysM Outcome) (hl : Ends P cur k yes) (hr : Ends P cur k no) :
    Ends P cur k (if c then yes else no) := by split <;> assumption

theorem bind_pure {P : Nat → Prop} {cur : Option Tid} {k : KernelData} {op : SysM Outcome}
    (he : Ends P cur k op) : Ends P cur k (op >>= fun out => pure out) :=
  ⟨fun pk0 hc hav hlay hside ran => by
    obtain ⟨v, mid, r1, r2⟩ := run_bind_ok ran
    cases r2; exact he.ok pk0 hc hav hlay hside r1,
   fun pk0 hc hav hlay hside ran => by
    rcases KWalk.run_bind_error ran with r1 | ⟨v, mid, _, r2⟩
    · exact he.grew pk0 hc hav hlay hside r1
    · cases r2⟩

theorem fatal {P : Nat → Prop} {cur : Option Tid} {origin : KernelData}
    (ready : Files.DeliveryReady origin) (pid : ProcessId) (status : ExitStatus) :
    Ends P cur origin (Exit.fatal pid status) :=
  ⟨fun _ _ hav hlay hside ran => by
    have hrCtx := hside.ready ready
    obtain ⟨hav', hsp, hmeta, hout⟩ := AvoidRel.exit_fatal hrCtx ran
    obtain ⟨hhand, _⟩ := Handled.fatal hrCtx ran
    exact ⟨hav.trans hav', hlay.trans (Space0Layout.of_sameSpace0 (by simp [KernelData.space?, hsp])),
      hside.trans ⟨NoKvmDevice.of_sameMetadata hmeta, hhand.ready⟩,
      hout ▸ ⟨fun _ _ => nofun, fun _ _ => nofun⟩⟩,
   fun {ctx sp start count rem} _ _ _ _ hside ran => by
    have hrCtx := hside.ready ready
    obtain ⟨initTask, hinitFound, hinitProc⟩ := Option.map_eq_some_iff.mp hrCtx.init
    unfold Exit.fatal at ran
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at ran
    rw [Files.check_init_exit_eq] at ran
    cases allowed : pid.requireNotGlobalInit _ with
    | error err =>
      rw [allowed] at ran; simp only [liftRequire] at ran
      have hne : err.stop ≠ .input (.grewStack sp start count rem) := by
        unfold MissingFact.stop; split <;> nofun
      exact (hne (Except.error.inj ran)).elim
    | ok x =>
      cases x
      have hnotInit : pid ≠ .namespaceInit := by
        intro eq; subst eq
        rw [hrCtx.root] at allowed
        have hbad : ProcessId.namespaceInit.requireNotGlobalInit (.known false) =
            .error .exitInitNamespace := rfl
        rw [hbad] at allowed; cases allowed
      simp only [allowed, liftRequire, StateT.run_pure, pure_bind] at ran
      cases hc : ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.commitGroup) pid status).run ctx with
      | error err =>
        rw [hc] at ran; simp only [bind, Except.bind] at ran
        rw [Files.commit_group_eq] at hc
        simp only [StateT.run_bind, StateT.run_get, pure_bind] at hc
        split at hc <;> cases hc; cases ran
      | ok pair =>
        obtain ⟨members, mid⟩ := pair
        have ⟨hlisted, _⟩ := Departs.commitGroup hc
        have hless := ChildKept.fewer_threads hinitFound (by rw [hinitProc]; exact hnotInit.symm)
        have hnoFast : (members.length == mid.kernel.tasks.size) = false := by
          rw [hlisted, ChildKept.commit_count hc]
          exact beq_eq_false_iff_ne.mpr (Nat.ne_of_lt hless)
        rw [hc] at ran
        dsimp only [bind, Except.bind] at ran
        simp only [hnoFast, Bool.false_and, Bool.false_eq_true, ite_false] at ran
        cases ran⟩

theorem socket_case {P : Nat → Prop} {cur : Option Tid} {origin : KernelData} (file : OpenFile)
    {f : Except Errno (SocketId × LinuxUser.Socket) → SysM Outcome}
    (bad : ∀ err, Ends P cur origin (f (.error err)))
    (good : ∀ id sock st, sock.protocolState = .vsock st → Ends P cur origin (f (.ok (id, sock)))) :
    Ends P cur origin (Socket.socketFromFile file >>= f) :=
  ⟨fun pk0 hc hav hlay hside ran => by
    rw [StateT.run_bind] at ran
    unfold Socket.socketFromFile at ran
    cases target : file.target <;>
      simp only [target, OpenTarget.testSocket, StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind] at ran <;>
      first | contradiction | exact (bad _).ok pk0 hc hav hlay hside ran | skip
    split at ran
    · rename_i sock lookup
      obtain ⟨st, kind⟩ := (hav.prefixData pk0).sockets _ sock lookup
      exact (good _ sock st kind).ok pk0 hc hav hlay hside ran
    · contradiction,
   fun pk0 hc hav hlay hside ran => by
    rw [StateT.run_bind] at ran
    unfold Socket.socketFromFile at ran
    cases target : file.target <;>
      simp only [target, OpenTarget.testSocket, StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind] at ran <;>
      first | cases ran | exact (bad _).grew pk0 hc hav hlay hside ran | skip
    split at ran
    · rename_i sock lookup
      obtain ⟨st, kind⟩ := (hav.prefixData pk0).sockets _ sock lookup
      exact (good _ sock st kind).grew pk0 hc hav hlay hside ran
    · cases ran⟩

theorem growing {P : Nat → Prop} {cur : Option Tid} {body : SysM Outcome}
    (hbody : ∀ k, Ends P cur k body) {ctx next : Context} {out : Outcome}
    (pk : PrefixData ctx.kernel) (hcur : ctx.kernel.current = cur)
    (ran : (growingStacks body).run ctx = .ok (out, next)) :
    AvoidRel P ctx.kernel next.kernel ∧ SideKept ctx.kernel next.kernel ∧ Walk.NoRestore out := by
  unfold growingStacks at ran
  dsimp only [StateT.run] at ran
  generalize fuelEq : ctx.answers.length + 1 = fuel at ran
  generalize stateEq : ctx.kernel = state at ran pk hcur ⊢
  generalize answersEq : ctx.answers = answers at ran
  clear fuelEq stateEq answersEq
  induction fuel generalizing state answers with
  | zero => contradiction
  | succ fuel ih =>
    conv at ran => lhs; whnf
    split at ran
    · rename_i sp start count rem hstep
      dsimp only at ran
      split at ran
      · rename_i stack hmap
        have hcurG : (StackGrowth.grow state ⟨sp⟩ start count stack.permissions stack.kind).current = cur := by
          unfold StackGrowth.grow; split <;> exact hcur
        have hgrow : AvoidRel P state (StackGrowth.grow state ⟨sp⟩ start count stack.permissions stack.kind) := by
          by_cases hpeer : (⟨sp⟩ : AddressSpaceId) ≠ ⟨0⟩
          · exact AvoidRel.grow_peer P state hpeer start count stack.permissions stack.kind
          · have hzero : sp = 0 := by
              have : (⟨sp⟩ : AddressSpaceId) = ⟨0⟩ := Classical.not_not.mp hpeer
              exact congrArg AddressSpaceId.val this
            subst hzero
            exact AvoidRel.grow_zero hmap (fun pk' => (hbody state).grew pk' hcur (.refl P _) (.refl _) (.refl _) hstep)
        obtain ⟨hih, hside, hpost⟩ := ih _ (hgrow.prefixData pk) hcurG _ ran
        exact ⟨hgrow.trans hih, (SideKept.grow state ..).trans hside, hpost⟩
      · contradiction
    · rename_i val mid accepted
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj ran)
      have r := (hbody state).ok pk hcur (.refl P _) (.refl _) (.refl _) accepted
      exact ⟨r.1, r.2.2.1, r.2.2.2⟩
    · contradiction

end Ends

theorem growing_yields {P : Nat → Prop} {cur : Option Tid} {α : Type} {body : SysM α}
    {post : α → Prop} (hbody : Yields P cur body post) {ctx next : Context} {v : α}
    (pk : PrefixData ctx.kernel) (hcur : ctx.kernel.current = cur)
    (ran : (growingStacks body).run ctx = .ok (v, next)) :
    AvoidRel P ctx.kernel next.kernel ∧ SideKept ctx.kernel next.kernel ∧ post v := by
  unfold growingStacks at ran
  dsimp only [StateT.run] at ran
  generalize fuelEq : ctx.answers.length + 1 = fuel at ran
  generalize stateEq : ctx.kernel = state at ran pk hcur ⊢
  generalize answersEq : ctx.answers = answers at ran
  clear fuelEq stateEq answersEq
  induction fuel generalizing state answers with
  | zero => contradiction
  | succ fuel ih =>
    conv at ran => lhs; whnf
    split at ran
    · rename_i sp start count rem hstep
      dsimp only at ran
      split at ran
      · rename_i stack hmap
        have hcurG : (StackGrowth.grow state ⟨sp⟩ start count stack.permissions stack.kind).current = cur := by
          unfold StackGrowth.grow; split <;> exact hcur
        have hgrow : AvoidRel P state (StackGrowth.grow state ⟨sp⟩ start count stack.permissions stack.kind) := by
          by_cases hpeer : (⟨sp⟩ : AddressSpaceId) ≠ ⟨0⟩
          · exact AvoidRel.grow_peer P state hpeer start count stack.permissions stack.kind
          · have hzero : sp = 0 := by
              have : (⟨sp⟩ : AddressSpaceId) = ⟨0⟩ := Classical.not_not.mp hpeer
              exact congrArg AddressSpaceId.val this
            subst hzero
            exact AvoidRel.grow_zero hmap (fun pk' => hbody.grew pk' hcur hstep)
        obtain ⟨hih, hside, hpost⟩ := ih _ (hgrow.prefixData pk) hcurG _ ran
        exact ⟨hgrow.trans hih, (SideKept.grow state ..).trans hside, hpost⟩
      · contradiction
    · rename_i val mid accepted
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj ran)
      have r := hbody.ok pk hcur accepted
      exact ⟨r.2.1, r.2.2.2.1, r.2.2.2.2⟩
    · contradiction

theorem growing_action {P : Nat → Prop} {cur : Option Tid} {α : Type} {body : SysM α}
    (hbody : Action P cur body) {ctx next : Context} {v : α}
    (pk : PrefixData ctx.kernel) (hcur : ctx.kernel.current = cur)
    (ran : (growingStacks body).run ctx = .ok (v, next)) :
    AvoidRel P ctx.kernel next.kernel ∧ SideKept ctx.kernel next.kernel :=
  let r := growing_yields (Yields.of_action hbody) pk hcur ran; ⟨r.1, r.2.1⟩

/-- Catalog dispatch returning `AvoidRel`, `SideKept`, and `post`. -/
theorem dispatch_at {P : Nat → Prop} {k : KernelData} {nr : BitVec 64} {raw answers cpu result}
    {handler : Handler} {post : Outcome → Prop} (pk : PrefixData k)
    (which : catalog.lookup nr = some handler)
    (footprint : ∀ {last out},
      (handler raw).run { kernel := k, answers := answers, cpu := cpu } = .ok (out, last) →
      AvoidRel P k last.kernel ∧ SideKept k last.kernel ∧ post out)
    (done : Syscalls.execute k nr raw answers cpu = .ok result) :
    AvoidRel P k result.kernel ∧ SideKept k result.kernel ∧ post result.outcome := by
  unfold Syscalls.execute at done
  rw [which] at done
  unfold runOutcome at done
  dsimp only at done
  cases eq : (withDriverReleaseOnReturn (handler raw)).run
      { kernel := k, answers := answers, cpu := cpu } with
  | error stop => rw [eq] at done; cases done
  | ok pair =>
    obtain ⟨out, ctx⟩ := pair
    rw [eq] at done
    have shape : result.kernel = ctx.kernel ∧ result.outcome = out := by
      rw [show ∀ (x : Outcome × Context) (f : Outcome × Context → Except Stop Result),
        (Except.ok x >>= f) = f x from fun _ _ => rfl] at done
      dsimp only at done
      split at done
      · first | cases done | simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at done
      · cases done; exact ⟨rfl, rfl⟩
    rw [shape.1, shape.2]
    unfold withDriverReleaseOnReturn at eq
    obtain ⟨inner, mid, bodyRan, rest⟩ := run_bind_ok eq
    obtain ⟨hav, hside, hpost⟩ := footprint bodyRan
    dsimp only at rest
    split at rest
    · obtain ⟨caller, c1, got, rest1⟩ := run_bind_ok rest
      obtain ⟨same, _⟩ := run_getCurrentTask got
      rw [same] at rest1
      obtain ⟨_, c2, sweep, tail⟩ := run_bind_ok rest1
      obtain ⟨hlast, hctx⟩ := Prod.mk.inj (Except.ok.inj tail)
      have hsame : c2 = mid := by
        have href : mid.kernel.allKvmReferenced = true := (hav.prefixData pk).noKvm.allKvmReferenced
        have hrun := VM.releaseUnheld_run_of_allKvmReferenced caller.space mid href
        change Kvm.releaseUnheld caller.space mid = .ok ((), c2) at sweep
        rw [hrun] at sweep
        exact (Prod.mk.inj (Except.ok.inj sweep)).2.symm
      rw [← hctx, ← hlast, hsame]
      exact ⟨hav, hside, hpost⟩
    · cases rest
      exact ⟨hav, hside, hpost⟩

/-! ### Reusable `KCur` action lemmas for user memory, time, and files -/

macro "kcur_step" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact KCur.Action.getState _ _
  | with_reducible exact KCur.Action.answer _ _
  | with_reducible exact KCur.Action.current _ _
  | with_reducible exact KCur.Action.task _ _
  | with_reducible exact KCur.Action.space _ _
  | with_reducible exact KCur.Action.process _ _
  | with_reducible exact KCur.Action.table _ _
  | with_reducible exact KCur.Action.fsContext _ _
  | with_reducible exact KCur.Action.entry _ _
  | with_reducible apply KCur.Action.ret
  | ((with_reducible apply KCur.Action.stop); intro _ _ _ _; first | nofun | (unfold MissingFact.stop; split <;> nofun))
  | with_reducible apply KCur.Action.succeeds
  | with_reducible apply KCur.Action.errors
  | with_reducible apply KCur.Action.required
  | with_reducible apply KCur.Action.checkUserAccess
  | with_reducible apply KCur.Action.checkUserString
  | with_reducible apply KCur.Action.failStore
  | with_reducible apply KCur.Action.setTime
  | with_reducible apply KCur.Action.branch
  | with_reducible refine KCur.Action.bind ?_ (fun _ => ?_)
  | split)

macro "kcur_from_step" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact KCur.From.of_action (KCur.Action.space _ _)
  | with_reducible exact KCur.From.of_action (KCur.Action.process _ _)
  | with_reducible exact KCur.From.of_action (KCur.Action.task _ _)
  | with_reducible exact KCur.From.of_action (KCur.Action.current _ _)
  | with_reducible exact KCur.From.of_action (KCur.Action.table _ _)
  | with_reducible exact KCur.From.of_action (KCur.Action.fsContext _ _)
  | with_reducible exact KCur.From.of_action (KCur.Action.answer _ _)
  | with_reducible apply KCur.From.of_action (KCur.Action.ret _ _ _)
  | ((with_reducible refine KCur.From.of_action (KCur.Action.stop _ _ _ ?_)); intro _ _ _ _; first | nofun | (unfold MissingFact.stop; split <;> nofun))
  | with_reducible apply KCur.From.of_action (KCur.Action.checkUserAccess _ _ ..)
  | with_reducible apply KCur.From.of_action (KCur.Action.checkUserString _ _ ..)
  | with_reducible apply KCur.From.of_action (KCur.Action.succeeds _ _ _)
  | with_reducible apply KCur.From.of_action (KCur.Action.errors _ _ _)
  | with_reducible apply KCur.From.of_action (KCur.Action.required _ _ ..)
  | with_reducible apply KCur.From.of_action (KCur.Action.failStore _ _ ..)
  | with_reducible refine KCur.From.getContext _ (fun _ _ _ _ _ _ => ?_)
  | with_reducible apply KCur.From.branch
  | with_reducible refine KCur.From.seq ?_ (fun _ => ?_)
  | split)

macro "kcur_ends_step" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible apply KCur.Ends.returns
  | with_reducible exact KCur.Ends.exits _ _
  | ((with_reducible apply KCur.Ends.stop); intro _ _ _ _; first | nofun | (unfold MissingFact.stop; split <;> nofun))
  | (apply KCur.Ends.blocking; trivial)
  | with_reducible refine KCur.Ends.getContext _ (fun _ _ _ _ _ _ => ?_)
  | with_reducible apply KCur.Ends.branch
  | with_reducible refine KCur.Ends.seq ?_ (fun _ => ?_)
  | split)

macro "kcur_yields_step" : tactic => `(tactic| (try dsimp only) <;> first
  | (apply KCur.Yields.ret (Outcome.returns _); exact ⟨fun _ _ => nofun, fun _ _ => nofun⟩)
  | (apply KCur.Yields.ret Outcome.exits; exact ⟨fun _ _ => nofun, fun _ _ => nofun⟩)
  | ((with_reducible apply KCur.Yields.stop); intro _ _ _ _; first | nofun | (unfold MissingFact.stop; split <;> nofun))
  | (apply KCur.Yields.blocking; trivial)
  | with_reducible apply KCur.Yields.branch
  | with_reducible refine KCur.Yields.bind ?_ (fun _ => ?_)
  | split)

/-! ### Reading the reply ahead (lean-x86)

`peekAnswer?`, `peekError?`, `peekAnswers`, `noAnswerLeft` and `answerAhead` only look at the
answers; `readCount`, `readIfNext`, `readLeadingError?`, `readAnswers` and `readErrorAnswerOrGap?`
consume them. None changes the kernel or fails with stack growth. -/

theorem Action.peekAnswer (P : Nat → Prop) (cur : Option Tid) :
    Action P cur LinuxUser.Syscalls.peekAnswer? := by
  unfold LinuxUser.Syscalls.peekAnswer?; repeat' kcur_step

theorem Action.peekError (P : Nat → Prop) (cur : Option Tid) :
    Action P cur LinuxUser.Syscalls.peekError? := by
  unfold LinuxUser.Syscalls.peekError?
  repeat' first | with_reducible exact Action.peekAnswer P cur | kcur_step

theorem Action.peekAnswers (P : Nat → Prop) (cur : Option Tid) (n : Nat) :
    Action P cur (LinuxUser.Syscalls.peekAnswers n) := by
  unfold LinuxUser.Syscalls.peekAnswers; repeat' kcur_step

theorem Action.noAnswerLeft (P : Nat → Prop) (cur : Option Tid) :
    Action P cur LinuxUser.Syscalls.noAnswerLeft := by
  unfold LinuxUser.Syscalls.noAnswerLeft; repeat' kcur_step

theorem Action.answerAhead (P : Nat → Prop) (cur : Option Tid) (a : Answer) :
    Action P cur (LinuxUser.Syscalls.answerAhead a) := by
  unfold LinuxUser.Syscalls.answerAhead; repeat' kcur_step

theorem Action.readCount (P : Nat → Prop) (cur : Option Tid) :
    Action P cur LinuxUser.Syscalls.readCount := by
  unfold LinuxUser.Syscalls.readCount; repeat' kcur_step

theorem Action.readIfNext (P : Nat → Prop) (cur : Option Tid) (a : Answer) :
    Action P cur (LinuxUser.Syscalls.readIfNext a) := by
  unfold LinuxUser.Syscalls.readIfNext
  repeat' first
    | with_reducible exact Action.peekAnswer P cur
    | with_reducible exact Action.discarded (Action.answer P cur)
    | kcur_step

theorem Action.readLeadingError (P : Nat → Prop) (cur : Option Tid)
    (takes : Errno → Prop) [DecidablePred takes] (strict : Bool) :
    Action P cur (LinuxUser.Syscalls.readLeadingError? takes strict) := by
  unfold LinuxUser.Syscalls.readLeadingError?
  repeat' first
    | with_reducible exact Action.peekError P cur
    | with_reducible exact Action.discarded (Action.answer P cur)
    | kcur_step

theorem Action.orGap (P : Nat → Prop) (cur : Option Tid) (es us : List Errno) (gap : String) :
    Action P cur (readErrorAnswerOrGap? es us gap) := by
  unfold readErrorAnswerOrGap?
  repeat' first | with_reducible exact Action.noAnswerLeft P cur | kcur_step

theorem Action.readAnswers (P : Nat → Prop) (cur : Option Tid) (count : Nat) :
    Action P cur (LinuxUser.Syscalls.readAnswers count) := by
  refine ⟨fun {ctx next value} _ hc ran => ?_, fun {ctx sp start ct rem} _ _ ran => ?_⟩
  · have same : next.kernel = ctx.kernel := by
      unfold LinuxUser.Syscalls.readAnswers at ran
      obtain ⟨c, mid, left, right⟩ := run_bind_ok ran
      cases left
      dsimp only at right
      split at right
      · first
          | cases right
          | (obtain ⟨_, _, bad, _⟩ := run_bind_ok right; cases bad)
      · first
          | (cases right; rfl)
          | (obtain ⟨_, _, setRun, right⟩ := run_bind_ok right
             obtain ⟨_, _, setRun', right⟩ := run_bind_ok right
             cases setRun; cases setRun'; cases right; rfl)
    rw [same]; exact ⟨hc, .refl P _, .refl _, .refl _⟩
  · exfalso
    unfold LinuxUser.Syscalls.readAnswers at ran
    rcases KWalk.run_bind_error ran with bad | ⟨c, mid, left, right⟩
    · cases bad
    · cases left
      dsimp only at right
      repeat' first
        | (cases right; done)
        | (rcases KWalk.run_bind_error right with right | ⟨_, _, _, right⟩)
        | split at right

/-- A `List.mapM` whose every step keeps the relation. -/
theorem Action.mapM {P : Nat → Prop} {cur : Option Tid} {α β : Type} {f : α → SysM β}
    (body : ∀ a, Action P cur (f a)) : ∀ xs : List α, Action P cur (xs.mapM f)
  | [] => by rw [List.mapM_nil]; exact Action.ret P cur _
  | a :: xs => by
    rw [List.mapM_cons]
    exact Action.bind (body a) fun _ => Action.bind (Action.mapM body xs) fun _ => Action.ret P cur _

/- `kcur_step` also steps over the read-ahead primitives. A macro only names the lemmas that exist
where it is defined, so these come as a further expansion, tried before the first. -/
macro_rules | `(tactic| kcur_step) => `(tactic| (try dsimp only) <;> first
  | with_reducible exact KCur.Action.peekAnswer _ _
  | with_reducible exact KCur.Action.peekError _ _
  | with_reducible apply KCur.Action.peekAnswers
  | with_reducible exact KCur.Action.noAnswerLeft _ _
  | with_reducible apply KCur.Action.answerAhead
  | with_reducible exact KCur.Action.readCount _ _
  | with_reducible apply KCur.Action.readIfNext
  | with_reducible apply KCur.Action.readLeadingError
  | with_reducible apply KCur.Action.readAnswers
  | with_reducible apply KCur.Action.orGap
  | with_reducible apply KCur.Action.discarded)

theorem copyToUser_current {k u : KernelData} {addr : Nat} {bytes : List UInt8}
    (written : k.copyToUser addr bytes = some u) : u.current = k.current := by
  unfold KernelData.copyToUser at written
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at written
  obtain ⟨task, _, _, _, _, _, rfl⟩ := written
  have go (n page : Nat) (s : KernelData) :
      (KernelData.copyFilePages.go task.space s page n).current = s.current := by
    induction n generalizing s page with
    | zero => rfl
    | succ n ih =>
      simp only [KernelData.copyFilePages.go]
      split <;> try rfl
      split <;> try rfl
      split <;> try rfl
      cases got : s.copyFilePage task.space page with
      | none => exact ih _ _
      | some ch =>
        have hch : ch.current = s.current := by
          unfold KernelData.copyFilePage at got
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at got
          obtain ⟨_, _, ⟨_, _⟩, _, rfl⟩ := got; rfl
        exact (ih _ _).trans hch
  unfold KernelData.copyFilePages
  split <;> first | rfl | exact go _ _ k

theorem Action.fault (P : Nat → Prop) (cur : Option Tid) (count reachable : Nat) :
    Action P cur (checkShortCopyFault count reachable) := by
  unfold checkShortCopyFault; repeat' kcur_step

theorem Action.time (P : Nat → Prop) (cur : Option Tid) (clock : Clock) :
    Action P cur (Time.readTime clock) := by
  unfold Time.readTime; repeat' kcur_step

theorem Action.readBytes (P : Nat → Prop) (cur : Option Tid) (addr : BitVec 64) (count : Nat) :
    Action P cur (readUserBytes addr count) := by
  unfold readUserBytes; repeat' kcur_step

theorem Action.readTimeSpec (P : Nat → Prop) (cur : Option Tid) (addr : BitVec 64) :
    Action P cur (readUserTimeSpec addr) := by
  unfold readUserTimeSpec
  repeat' first | with_reducible apply Action.readBytes | kcur_step

theorem Action.copy_count (P : Nat → Prop) (cur : Option Tid) (addr : BitVec 64)
    (bytes : List UInt8) (count : Nat) (full : Bool)
    (ok : cur ≠ some pid1 ∨ ∀ i < min bytes.length count, ¬ P (addr.toNat + i)) :
    Action P cur (writeUserBytesWithCount addr bytes count full) := by
  apply From.action; intro origin
  -- lean-x86: `writeUserBytesWithCount` reads how `writeUserBytesEnd` ended.
  unfold writeUserBytesWithCount writeUserBytesEnd
  repeat' first
    | (apply From.set
       · exact (copyToUser_current (by assumption)).trans (by assumption)
       · exact AvoidRel.trans (by assumption) (AvoidRel.copyToUser_any (by assumption) (by
           rcases ok with hne | hdisj
           · exact .inl (by rw [‹KernelData.current _ = cur›]; exact hne)
           · right; intro i hi
             have hlt : i < min bytes.length count := by
               have : (bytes.take count).length ≤ min bytes.length count := by simp; omega
               omega
             exact hdisj i hlt))
       · exact Space0Layout.trans (by assumption) (Space0Layout.copyToUser (by assumption))
       · exact SideKept.trans (by assumption) (SideKept.copyToUser (by assumption)))
    | with_reducible apply From.of_action (Action.fault _ _ ..)
    | kcur_from_step

theorem Action.write (P : Nat → Prop) (cur : Option Tid) (addr : BitVec 64)
    (bytes : List UInt8) (full : Bool)
    (ok : cur ≠ some pid1 ∨ ∀ i < bytes.length, ¬ P (addr.toNat + i)) :
    Action P cur (writeUserBytes addr bytes full) := by
  unfold writeUserBytes
  repeat' first
    | (with_reducible apply Action.copy_count
       exact ok.imp id fun h i hi => h i (Nat.lt_of_lt_of_le hi (Nat.min_le_left _ _)))
    | kcur_step

private theorem copyToUser_if_fields {P : Nat → Prop} {k u : KernelData} {c : Prop} [Decidable c]
    {addr : Nat} {bytes : List UInt8}
    (ok : (if c then k.copyToUser addr bytes else none) = some u)
    (disj : k.current ≠ some pid1 ∨ ∀ i < bytes.length, ¬ P (addr + i)) :
    u.current = k.current ∧ AvoidRel P k u ∧ Space0Layout k u ∧ SideKept k u := by
  split at ok
  · exact ⟨copyToUser_current ok, AvoidRel.copyToUser_any ok disj,
      Space0Layout.copyToUser ok, SideKept.copyToUser ok⟩
  · cases ok

theorem Action.writeScalar (P : Nat → Prop) (cur : Option Tid) (count : Nat)
    (addr : BitVec 64) (val : BitVec (8 * count))
    (ok : cur ≠ some pid1 ∨ ∀ i < count, ¬ P (addr.toNat + i)) :
    Action P cur ((privconst% LinuxUser.Syscalls.UserMemory LinuxUser.Syscalls.writeUserScalar) count addr val) := by
  apply From.action; intro origin
  rw [ProvableZdr.Gate.LinuxLemmas.writeUserScalar_def]
  repeat' first
    | (have hfields := copyToUser_if_fields (P := P) (by assumption) (by
         rcases ok with hne | hdisj
         · exact .inl (by rw [‹KernelData.current _ = cur›]; exact hne)
         · right; intro i hi
           have hlen : (littleEndianBytes val.toNat count).length = count := by simp [littleEndianBytes]
           exact hdisj i (hlen ▸ hi))
       exact From.set (hfields.1.trans (by assumption)) (AvoidRel.trans (by assumption) hfields.2.1)
         (Space0Layout.trans (by assumption) hfields.2.2.1) (SideKept.trans (by assumption) hfields.2.2.2))
    | kcur_from_step

theorem Action.write32 (P : Nat → Prop) (cur : Option Tid) (addr : BitVec 64) (val : BitVec 32)
    (ok : cur ≠ some pid1 ∨ ∀ i < 4, ¬ P (addr.toNat + i)) :
    Action P cur (writeUser32 addr val) :=
  Action.writeScalar P cur 4 addr val ok

theorem Action.descriptor (P : Nat → Prop) (cur : Option Tid) (k : KernelData) (tab : FileTable) (n : Nat) :
    Action P cur (Files.descriptorContext? k tab n) := by
  unfold Files.descriptorContext?; repeat' kcur_step

theorem Action.openDescription (P : Nat → Prop) (cur : Option Tid) (fd : BitVec 32) :
    Action P cur (Files.openDescription? fd) := by
  unfold Files.openDescription?
  repeat' first | with_reducible apply Action.descriptor | kcur_step

theorem Action.limit (P : Nat → Prop) (cur : Option Tid) (resource : Nat) :
    Action P cur (Files.resourceLimit resource) := by
  unfold Files.resourceLimit; repeat' kcur_step

theorem Action.reservation (P : Nat → Prop) (cur : Option Tid) (table : FileTable)
    (lim : Nat) (ceil : Option Nat) (minFd : Nat) :
    Action P cur (Files.DescriptorReservationChoice.read table lim ceil minFd) := by
  unfold Files.DescriptorReservationChoice.read; repeat' kcur_step

theorem Action.putUser (P : Nat → Prop) (cur : Option Tid) (addr val : BitVec 64)
    (ok : cur ≠ some pid1 ∨ ∀ i < 8, ¬ P (addr.toNat + i)) :
    Action P cur (Syscalls.putUser addr val) := by
  apply From.action; intro origin
  unfold Syscalls.putUser
  repeat' first
    | (apply From.set
       · exact (copyToUser_current (by assumption)).trans (by assumption)
       · exact AvoidRel.trans (by assumption) (AvoidRel.copyToUser_any (by assumption) (by
           rcases ok with hne | hdisj
           · exact .inl (by rw [‹KernelData.current _ = cur›]; exact hne)
           · right; intro i hi
             have hlen : (littleEndianBytes val.toNat 8).length = 8 := by simp [littleEndianBytes]
             exact hdisj i (hlen ▸ hi)))
       · exact Space0Layout.trans (by assumption) (Space0Layout.copyToUser (by assumption))
       · exact SideKept.trans (by assumption) (SideKept.copyToUser (by assumption)))
    | kcur_from_step

end KCur

/-! ## Syscall handler proofs (23 of 30 numbers in `childReplyNumbers`) -/

namespace PrefixSyscalls
open KCur

/-! ### `pause` (34), `setresuid` (117), `setresgid` (119), `set_tid_address` (218) -/

theorem pause {P : Nat → Prop} {k raw answers cpu r} (pk : PrefixData k)
    (ran : Syscalls.execute k 34 raw answers cpu = .ok r) :
    AvoidRel P k r.kernel ∧ SideKept k r.kernel ∧ Walk.NoRestore r.outcome :=
  dispatch_at pk (handler := fun _ => Pause.execute) rfl
    (fun body => let res := (Yields.blocking P k.current .pause trivial).ok pk rfl body
      ⟨res.2.1, res.2.2.2.1, res.2.2.2.2⟩) ran

set_option maxHeartbeats 4000000 in
private theorem setresid_cur (P : Nat → Prop) (cur : Option Tid) (kind : Setresid.Kind)
    (raw : RawArguments) : Action P cur (Setresid.execute kind raw) := by
  unfold Setresid.execute
  cases kind <;> dsimp only <;> repeat' first
    | with_reducible exact Action.modifyCurrentTask_fields P cur _ (fun _ => rfl) (fun _ => rfl)
    | kcur_step

theorem setresuid {P : Nat → Prop} {k raw answers cpu r} (pk : PrefixData k)
    (ran : Syscalls.execute k 117 raw answers cpu = .ok r) :
    AvoidRel P k r.kernel ∧ SideKept k r.kernel ∧ Walk.NoRestore r.outcome :=
  dispatch_at pk (handler := Handler.returning fun raw => Setresid.execute .user raw) rfl
    (fun body => let res := (Yields.returning raw (setresid_cur P k.current .user raw)).ok pk rfl body
      ⟨res.2.1, res.2.2.2.1, res.2.2.2.2⟩) ran

theorem setresgid {P : Nat → Prop} {k raw answers cpu r} (pk : PrefixData k)
    (ran : Syscalls.execute k 119 raw answers cpu = .ok r) :
    AvoidRel P k r.kernel ∧ SideKept k r.kernel ∧ Walk.NoRestore r.outcome :=
  dispatch_at pk (handler := Handler.returning fun raw => Setresid.execute .group raw) rfl
    (fun body => let res := (Yields.returning raw (setresid_cur P k.current .group raw)).ok pk rfl body
      ⟨res.2.1, res.2.2.2.1, res.2.2.2.2⟩) ran

private theorem setTidAddress_cur (P : Nat → Prop) (cur : Option Tid) (addr : BitVec 64) :
    Action P cur (SetTidAddress.execute addr) := by
  unfold SetTidAddress.execute
  repeat' first
    | with_reducible exact Action.modifyCurrentTask_fields P cur _ (fun _ => rfl) (fun _ => rfl)
    | kcur_step

theorem set_tid_address {P : Nat → Prop} {k raw answers cpu r} (pk : PrefixData k)
    (ran : Syscalls.execute k 218 raw answers cpu = .ok r) :
    AvoidRel P k r.kernel ∧ SideKept k r.kernel ∧ Walk.NoRestore r.outcome :=
  dispatch_at pk (handler := Handler.returning fun raw => SetTidAddress.execute raw.arg1) rfl
    (fun body => let res := (Yields.returning raw (setTidAddress_cur P k.current raw.arg1)).ok pk rfl body
      ⟨res.2.1, res.2.2.2.1, res.2.2.2.2⟩) ran

/-! ### `getrandom` (318) -/

private theorem randomBytes_cur (P : Nat → Prop) (cur : Option Tid) (count : Nat) :
    Action P cur ((privconst% LinuxUser.Syscalls.Getrandom LinuxUser.Syscalls.Getrandom.readBytes) count) := by
  -- lean-x86 reads the bytes' answers with `readAnswers`.
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Getrandom `LinuxUser.Syscalls.Getrandom.readBytes))))
  repeat' first
    | with_reducible apply Action.readAnswers
    | (with_reducible apply Action.mapM; intro _)
    | kcur_step

private theorem randomChoice_cur (P : Nat → Prop) (cur : Option Tid) (ready : Bool)
    (args : Getrandom.Arguments) : Action P cur (Getrandom.Choice.read ready args) := by
  unfold Getrandom.Choice.read; repeat' kcur_step

private theorem randomEffect_avoid {P : Nat → Prop} {k : KernelData} {a : Getrandom.Arguments}
    {bytes : List UInt8} {e : LinuxUser.Syscalls.Effect}
    (ok : k.current ≠ some pid1 ∨ ∀ i < a.count, ¬ P (a.address.toNat + i))
    (chosen : Getrandom.complete k a bytes = some e) :
    e.kernel.current = k.current ∧ AvoidRel P k e.kernel ∧
    Space0Layout k e.kernel ∧ SideKept k e.kernel := by
  unfold Getrandom.complete at chosen
  let next := if !a.has Getrandom.GRND_INSECURE then { k with randomReady := true } else k
  have readyEq : (if !a.has Getrandom.GRND_INSECURE then { k with randomReady := true } else k) = next := rfl
  dsimp only at chosen; rw [readyEq] at chosen
  have hnext : next.current = k.current ∧ AvoidRel P k next ∧ Space0Layout k next ∧ SideKept k next := by
    unfold next; split <;> exact ⟨rfl, AvoidRel.of_same, Space0Layout.of_sameSpace0 rfl, SideKept.of_same⟩
  by_cases amount : bytes.length ≤ a.count
  · by_cases region : AddressSpace.isUserRange a.address.toNat a.count = true
    · cases stored : next.copyToUser a.address.toNat bytes with
      | none => simp [guard, amount, region, stored] at chosen
      | some u =>
        have same : e.kernel = u := by simp [guard, amount, region, stored] at chosen; cases chosen; rfl
        rw [same]
        refine ⟨(KCur.copyToUser_current stored).trans hnext.1,
          hnext.2.1.trans (AvoidRel.copyToUser_any stored ?_),
          hnext.2.2.1.trans (Space0Layout.copyToUser stored),
          hnext.2.2.2.trans (SideKept.copyToUser stored)⟩
        rcases ok with hne | hdisj
        · exact .inl (hnext.1 ▸ hne)
        · exact .inr fun i hi => hdisj i (Nat.lt_of_lt_of_le hi amount)
    · have no : AddressSpace.isUserRange a.address.toNat a.count = false := by simpa using region
      cases bytes with
      | nil => simp [guard, no] at chosen; cases chosen; exact hnext
      | cons x xs =>
        have size : xs.length + 1 ≤ a.count := amount
        simp [guard, size, no] at chosen; cases chosen
  · simp [guard, amount] at chosen; cases chosen

private theorem getrandomBody_cur (P : Nat → Prop) (cur : Option Tid) (args : Getrandom.Arguments)
    (ok : cur ≠ some pid1 ∨ ∀ i < args.count, ¬ P (args.address.toNat + i)) :
    Action P cur (Getrandom.execute args) := by
  apply From.action; intro origin
  unfold Getrandom.execute
  repeat' first
    | (have he := randomEffect_avoid (P := P) (ok.imp (fun h => ‹KernelData.current _ = cur› ▸ h) id) (by assumption)
       exact From.effect _ (he.1.trans (by assumption)) (AvoidRel.trans (by assumption) he.2.1)
         (Space0Layout.trans (by assumption) he.2.2.1) (SideKept.trans (by assumption) he.2.2.2))
    | with_reducible apply From.of_action (Action.fault _ _ ..)
    | with_reducible apply From.of_action (randomBytes_cur _ _ _)
    | with_reducible apply From.of_action (randomChoice_cur _ _ _ _)
    | kcur_from_step

theorem getrandom {P : Nat → Prop} {k raw answers cpu r} (pk : PrefixData k)
    (ok : k.current ≠ some pid1 ∨ ∀ i < raw.arg2.toNat, ¬ P (raw.arg1.toNat + i))
    (ran : Syscalls.execute k 318 raw answers cpu = .ok r) :
    AvoidRel P k r.kernel ∧ SideKept k r.kernel ∧ Walk.NoRestore r.outcome :=
  dispatch_at pk (handler := Handler.returning fun raw =>
      growingStacks (Getrandom.execute (Getrandom.Arguments.decode raw))) rfl
    (fun body => by
      obtain ⟨v, inner, good⟩ := Walk.returning_run body
      have ok' : k.current ≠ some pid1 ∨
          ∀ i < (Getrandom.Arguments.decode raw).count, ¬ P ((Getrandom.Arguments.decode raw).address.toNat + i) :=
        ok.imp id fun h i hi => h i (Nat.lt_of_lt_of_le hi (by unfold Getrandom.Arguments.decode; exact Nat.min_le_left _ _))
      have res := growing_action (getrandomBody_cur P k.current (Getrandom.Arguments.decode raw) ok') pk rfl inner
      exact ⟨res.1, res.2, good⟩) ran

/-! ### `clock_gettime` (228) and `clock_nanosleep` (230) -/

private theorem readClock_cur (P : Nat → Prop) (cur : Option Tid) (id : Nat) :
    Action P cur ((privconst% LinuxUser.Syscalls.Time.ClockGettime
      LinuxUser.Syscalls.Time.ClockGettime.readClock) id) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Time.ClockGettime `LinuxUser.Syscalls.Time.ClockGettime.readClock))))
  repeat' kcur_step

private theorem clockChoice_cur (P : Nat → Prop) (cur : Option Tid) (clock : Clock) :
    Action P cur (Time.ClockGettime.Choice.read clock) := by
  unfold Time.ClockGettime.Choice.read
  repeat' first | with_reducible exact Action.time P cur _ | kcur_step

private theorem clockBody_cur (P : Nat → Prop) (cur : Option Tid) (args : Time.ClockGettime.Arguments)
    (ok : cur ≠ some pid1 ∨ ∀ i < 16, ¬ P (args.address.toNat + i)) :
    Action P cur (Time.ClockGettime.execute args) := by
  unfold Time.ClockGettime.execute
  repeat' first
    | with_reducible apply readClock_cur
    | with_reducible apply clockChoice_cur
    | with_reducible apply Action.time
    | (apply Action.write
       exact ok.imp id fun h i hi => h i (by simp [TimeSpec.encode] at hi; omega))
    | with_reducible exact Action.modifyCurrentTask_fields P cur _ (fun _ => rfl) (fun _ => rfl)
    | (apply Action.modifyProcess; intro _; rfl)
    | kcur_step

theorem clock_gettime {P : Nat → Prop} {k raw answers cpu r} (pk : PrefixData k)
    (ok : k.current ≠ some pid1 ∨ ∀ i < 16, ¬ P (raw.arg2.toNat + i))
    (ran : Syscalls.execute k 228 raw answers cpu = .ok r) :
    AvoidRel P k r.kernel ∧ SideKept k r.kernel ∧ Walk.NoRestore r.outcome :=
  dispatch_at pk (handler := Handler.returning fun raw =>
      growingStacks (Time.ClockGettime.execute (Time.ClockGettime.Arguments.decode raw))) rfl
    (fun body => by
      obtain ⟨v, inner, good⟩ := Walk.returning_run body
      have res := growing_action (clockBody_cur P k.current (Time.ClockGettime.Arguments.decode raw) ok) pk rfl inner
      exact ⟨res.1, res.2, good⟩) ran

private theorem timerClock_cur (P : Nat → Prop) (cur : Option Tid) (id : Int) (abs : Bool) :
    Action P cur ((privconst% LinuxUser.Syscalls.Time.Nanosleep
      LinuxUser.Syscalls.Time.Nanosleep.timerClock) id abs) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Time.Nanosleep `LinuxUser.Syscalls.Time.Nanosleep.timerClock))))
  repeat' kcur_step

private theorem deadline_cur (P : Nat → Prop) (cur : Option Tid) (clock : Clock) (n : Int) :
    Action P cur (Time.deadlineIn clock n) := by
  unfold Time.deadlineIn
  repeat' first | with_reducible apply Action.time | kcur_step

private theorem sleepBody_cur (P : Nat → Prop) (cur : Option Tid) (args : Time.Nanosleep.Arguments) :
    Yields P cur (Time.Nanosleep.execute args) Walk.NoRestore := by
  unfold Time.Nanosleep.execute
  repeat' first
    | with_reducible apply timerClock_cur
    | with_reducible apply Action.readTimeSpec
    | with_reducible apply deadline_cur
    | with_reducible exact Action.modifyCurrentTask_fields P cur _ (fun _ => rfl) (fun _ => rfl)
    | kcur_yields_step
    | kcur_step

theorem clock_nanosleep {P : Nat → Prop} {k raw answers cpu r} (pk : PrefixData k)
    (ran : Syscalls.execute k 230 raw answers cpu = .ok r) :
    AvoidRel P k r.kernel ∧ SideKept k r.kernel ∧ Walk.NoRestore r.outcome :=
  dispatch_at pk (handler := fun raw =>
      growingStacks (Time.Nanosleep.execute (Time.Nanosleep.Arguments.decode raw))) rfl
    (fun body => growing_yields (sleepBody_cur P k.current _) pk rfl body) ran

/-! ### `prlimit64` (302), peer only -/

private theorem limitChoice_cur (P : Nat → Prop) (cur : Option Tid) (args target newRead) :
    Action P cur (Prlimit64.Choice.read args target newRead) := by
  unfold Prlimit64.Choice.read
  repeat' first | with_reducible apply Action.fault | kcur_step

private theorem storePair_cur {P : Nat → Prop} {cur : Option Tid} {origin u : KernelData}
    (hpeer : cur ≠ some pid1) (hcur : u.current = cur)
    (hav : AvoidRel P origin u) (hlay : Space0Layout origin u) (hside : SideKept origin u)
    (address pair count) :
    From P cur origin (Prlimit64.storePair u address pair count) := by
  -- lean-x86: `storePair` installs `u`, then copies the old pair out.
  unfold Prlimit64.storePair
  repeat' first
    | exact From.set hcur hav hlay hside
    | with_reducible apply From.of_action (Action.copy_count _ _ _ _ _ _ (.inl hpeer))
    | with_reducible apply From.of_action (Action.fault _ _ ..)
    | kcur_from_step

set_option maxHeartbeats 800000 in
theorem limitBody_cur (P : Nat → Prop) (cur : Option Tid) (hpeer : cur ≠ some pid1)
    (args : Prlimit64.Arguments) : Action P cur (Prlimit64.execute args) := by
  apply From.action; intro origin
  unfold Prlimit64.execute
  repeat' first
    | (apply From.effect
       · dsimp only [LinuxUser.Syscalls.Effect.returning]; assumption
       · dsimp only [LinuxUser.Syscalls.Effect.returning]
         first | assumption | (apply AvoidRel.trans; assumption; apply AvoidRel.modifyProcess; intro _; rfl)
       · dsimp only [LinuxUser.Syscalls.Effect.returning]; assumption
       · dsimp only [LinuxUser.Syscalls.Effect.returning]
         first | assumption | (apply SideKept.trans; assumption; refine ⟨id, ?_⟩; apply ReadyKept.modifyProcess; intro _; rfl))
    | (apply storePair_cur hpeer
       · assumption
       · first | assumption | (apply AvoidRel.trans; assumption; apply AvoidRel.modifyProcess; intro _; rfl)
       · assumption
       · first | assumption | (apply SideKept.trans; assumption; refine ⟨id, ?_⟩; apply ReadyKept.modifyProcess; intro _; rfl))
    | with_reducible apply From.of_action (limitChoice_cur ..)
    | kcur_from_step

theorem prlimit64 {P : Nat → Prop} {k raw answers cpu r} (pk : PrefixData k)
    (hpeer : k.current ≠ some pid1)
    (ran : Syscalls.execute k 302 raw answers cpu = .ok r) :
    AvoidRel P k r.kernel ∧ SideKept k r.kernel ∧ Walk.NoRestore r.outcome :=
  dispatch_at pk (handler := Handler.returning fun raw =>
      growingStacks (Prlimit64.execute (Prlimit64.Arguments.decode raw))) rfl
    (fun body => by
      obtain ⟨v, inner, good⟩ := Walk.returning_run body
      have res := growing_action (limitBody_cur P k.current hpeer _) pk rfl inner
      exact ⟨res.1, res.2, good⟩) ran

/-! ### `mprotect` (10), `munmap` (11), `brk` (12), peer only -/

private theorem rangeChoice_cur (P : Nat → Prop) (cur : Option Tid) (n errs) :
    Action P cur (Memory.RangeChoice.read n errs) := by
  unfold Memory.RangeChoice.read; repeat' kcur_step

private theorem unmapChoice_cur (P : Nat → Prop) (cur : Option Tid) (sp args) :
    Action P cur (Memory.Munmap.Choice.read sp args) := by
  unfold Memory.Munmap.Choice.read; repeat' kcur_step

private theorem protectEffect_peer {P : Nat → Prop} (k : KernelData) {sid : AddressSpaceId}
    (hpeer : sid ≠ ⟨0⟩) (sp args choice) :
    (Memory.Mprotect.effect k sid sp args choice).kernel.current = k.current ∧
    AvoidRel P k (Memory.Mprotect.effect k sid sp args choice).kernel ∧
    Space0Layout k (Memory.Mprotect.effect k sid sp args choice).kernel ∧
    SideKept k (Memory.Mprotect.effect k sid sp args choice).kernel := by
  unfold Memory.Mprotect.effect Memory.Mprotect.protect
  repeat' first
    | exact ⟨rfl, AvoidRel.refl P _, Space0Layout.refl _, SideKept.refl _⟩
    | (dsimp only [LinuxUser.Syscalls.Effect.returning]
       first
         | exact ⟨rfl, AvoidRel.refl P _, Space0Layout.refl _, SideKept.refl _⟩
         | exact ⟨rfl, AvoidRel.protectPages_peer P k hpeer ..,
             Space0Layout.of_sameSpace0 (TwoProcessFrame.modifySpace_peer k hpeer _), SideKept.of_same⟩
         | exact ⟨rfl, (AvoidRel.protectPages_peer P k hpeer ..).trans (AvoidRel.splitRange_peer P _ hpeer ..),
             Space0Layout.of_sameSpace0 ((TwoProcessFrame.modifySpace_peer _ hpeer _).trans
               (TwoProcessFrame.modifySpace_peer k hpeer _)), SideKept.of_same⟩)
    | split

private theorem unmapEffect_peer {P : Nat → Prop} {sp} (k : KernelData) {sid : AddressSpaceId}
    (hpeer : sid ≠ ⟨0⟩) (args) (choice : Memory.Munmap.Choice sp args) :
    (Memory.Munmap.effect k sid args choice).kernel.current = k.current ∧
    AvoidRel P k (Memory.Munmap.effect k sid args choice).kernel ∧
    Space0Layout k (Memory.Munmap.effect k sid args choice).kernel ∧
    SideKept k (Memory.Munmap.effect k sid args choice).kernel := by
  cases choice <;> cases valid : Memory.Munmap.valid args <;>
    simp only [Memory.Munmap.effect, valid, Bool.false_eq_true, ite_false, ite_true,
      LinuxUser.Syscalls.Effect.returning] <;>
    first
      | exact ⟨by first | trivial | rfl, AvoidRel.refl P _, Space0Layout.refl _, SideKept.refl _⟩
      | exact ⟨by first | trivial | rfl, AvoidRel.splitRange_peer P k hpeer ..,
          Space0Layout.of_sameSpace0 (TwoProcessFrame.modifySpace_peer k hpeer _), SideKept.of_same⟩
      | exact ⟨by first | trivial | rfl, AvoidRel.unmapPages_peer P k hpeer ..,
          Space0Layout.of_sameSpace0 (TwoProcessFrame.modifySpace_peer k hpeer _), SideKept.of_same⟩

private theorem protectBody_cur (P : Nat → Prop) (cur : Option Tid) (hpeer : cur ≠ some pid1)
    (args : Memory.Mprotect.Arguments) : Action P cur (Memory.Mprotect.execute args) := by
  apply From.action; intro origin
  unfold Memory.Mprotect.execute
  repeat' first
    | (apply From.effect
       · exact (protectEffect_peer (P := P) _ (by assumption) _ _ _).1.trans (by assumption)
       · exact AvoidRel.trans (by assumption) (protectEffect_peer (P := P) _ (by assumption) _ _ _).2.1
       · exact Space0Layout.trans (by assumption) (protectEffect_peer (P := P) _ (by assumption) _ _ _).2.2.1
       · exact SideKept.trans (by assumption) (protectEffect_peer (P := P) _ (by assumption) _ _ _).2.2.2)
    | with_reducible apply From.of_action (rangeChoice_cur ..)
    | with_reducible refine From.getPeerTask hpeer (fun _ _ => ?_)
    | kcur_from_step

private theorem unmapBody_cur (P : Nat → Prop) (cur : Option Tid) (hpeer : cur ≠ some pid1)
    (args : Memory.Munmap.Arguments) : Action P cur (Memory.Munmap.execute args) := by
  apply From.action; intro origin
  unfold Memory.Munmap.execute
  repeat' first
    | (apply From.effect
       · exact (unmapEffect_peer (P := P) _ (by assumption) _ _).1.trans (by assumption)
       · exact AvoidRel.trans (by assumption) (unmapEffect_peer (P := P) _ (by assumption) _ _).2.1
       · exact Space0Layout.trans (by assumption) (unmapEffect_peer (P := P) _ (by assumption) _ _).2.2.1
       · exact SideKept.trans (by assumption) (unmapEffect_peer (P := P) _ (by assumption) _ _).2.2.2)
    | with_reducible apply From.of_action (unmapChoice_cur ..)
    | with_reducible refine From.getPeerTask hpeer (fun _ _ => ?_)
    | kcur_from_step

/-- lean-x86 decides the data-limit refusal purely (`dataRefusal`) and reads the
reply's verdict through `Brk.Choice.read`. -/
private theorem brkChoice_cur (P : Nat → Prop) (cur : Option Tid) (unresolved crosses : Bool) :
    Action P cur (Memory.Brk.Choice.read unresolved crosses) := by
  unfold Memory.Brk.Choice.read; repeat' kcur_step

set_option maxHeartbeats 2000000 in
private theorem brkBody_cur (P : Nat → Prop) (cur : Option Tid) (hpeer : cur ≠ some pid1)
    (args : Memory.Brk.Arguments) : Action P cur (Memory.Brk.execute args) := by
  apply From.action; intro origin
  unfold Memory.Brk.execute
  repeat' first
    | (apply From.of_action
       apply Action.update
       · intro _; rfl
       · intro k _ _
         first
           | exact AvoidRel.splitRange_peer P k (by assumption) ..
           | exact AvoidRel.unmapPages_peer P k (by assumption) ..
           | exact AvoidRel.mapFreshPages_peer P k (by assumption) ..
           | exact AvoidRel.programBreak_peer P k (by assumption) _
       · intro k _ _
         first
           | exact Space0Layout.of_sameSpace0 (TwoProcessFrame.modifySpace_peer k (by assumption) _)
           | exact Space0Layout.of_sameSpace0 (by
               unfold KernelData.mapFreshPages; exact TwoProcessFrame.modifySpace_peer _ (by assumption) _)
       · intro _; exact SideKept.of_same)
    | with_reducible apply From.of_action (brkChoice_cur ..)
    | with_reducible refine From.getPeerTask hpeer (fun _ _ => ?_)
    | kcur_from_step

theorem mprotect {P : Nat → Prop} {k raw answers cpu r} (pk : PrefixData k)
    (hpeer : k.current ≠ some pid1) (ran : Syscalls.execute k 10 raw answers cpu = .ok r) :
    AvoidRel P k r.kernel ∧ SideKept k r.kernel ∧ Walk.NoRestore r.outcome :=
  dispatch_at pk (handler := Handler.returning fun a =>
      Memory.Mprotect.execute (Memory.Mprotect.Arguments.decode a)) rfl
    (fun body => let res := (Yields.returning raw (protectBody_cur P k.current hpeer _)).ok pk rfl body
      ⟨res.2.1, res.2.2.2.1, res.2.2.2.2⟩) ran

theorem munmap {P : Nat → Prop} {k raw answers cpu r} (pk : PrefixData k)
    (hpeer : k.current ≠ some pid1) (ran : Syscalls.execute k 11 raw answers cpu = .ok r) :
    AvoidRel P k r.kernel ∧ SideKept k r.kernel ∧ Walk.NoRestore r.outcome :=
  dispatch_at pk (handler := Handler.returning fun a =>
      Memory.Munmap.execute (Memory.Munmap.Arguments.decode a)) rfl
    (fun body => let res := (Yields.returning raw (unmapBody_cur P k.current hpeer _)).ok pk rfl body
      ⟨res.2.1, res.2.2.2.1, res.2.2.2.2⟩) ran

theorem brk {P : Nat → Prop} {k raw answers cpu r} (pk : PrefixData k)
    (hpeer : k.current ≠ some pid1) (ran : Syscalls.execute k 12 raw answers cpu = .ok r) :
    AvoidRel P k r.kernel ∧ SideKept k r.kernel ∧ Walk.NoRestore r.outcome :=
  dispatch_at pk (handler := Handler.returning fun a =>
      Memory.Brk.execute (Memory.Brk.Arguments.decode a)) rfl
    (fun body => let res := (Yields.returning raw (brkBody_cur P k.current hpeer _)).ok pk rfl body
      ⟨res.2.1, res.2.2.2.1, res.2.2.2.2⟩) ran

/-! ### `lseek` (8) -/

private theorem seekOffset_cur {P : Nat → Prop} {cur : Option Tid} {origin k : KernelData} {tab : FileTable}
    (desc : Files.DescriptorContext k tab) (n : Nat)
    (hc : k.current = cur) (hav : AvoidRel P origin k) (hl : Space0Layout origin k) (hs : SideKept origin k) :
    From P cur origin (applyEffect ((privconst% LinuxUser.Syscalls.Files.Lseek
      LinuxUser.Syscalls.Files.Lseek.seekResult) k desc n)) :=
  From.effect _ hc (hav.trans (AvoidRel.setOpenFileOffset desc.openFilePresent n)) hl (hs.trans SideKept.of_same)

private theorem seekBasic_cur {P : Nat → Prop} {cur : Option Tid} {origin k : KernelData} {tab : FileTable}
    (desc : Files.DescriptorContext k tab) (bounds base disp)
    (hc : k.current = cur) (hav : AvoidRel P origin k) (hl : Space0Layout origin k) (hs : SideKept origin k) :
    From P cur origin ((privconst% LinuxUser.Syscalls.Files.Lseek
      LinuxUser.Syscalls.Files.Lseek.seekBasic) k desc bounds base disp) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Files.Lseek `LinuxUser.Syscalls.Files.Lseek.seekBasic))))
  repeat' first
    | exact seekOffset_cur desc _ hc hav hl hs
    | exact From.effect _ hc hav hl hs
    | kcur_from_step

private theorem seekRoute_cur (P : Nat → Prop) (cur : Option Tid) {k : KernelData} {tab : FileTable}
    (desc : Files.DescriptorContext k tab) {op}
    (method : Files.FileOperations.llseekRoute desc = .method op) :
    Action P cur op := by
  unfold Files.FileOperations.llseekRoute at method
  split at method <;> try contradiction
  · cases method; unfold DriverFile.llseek; repeat' kcur_step
  · split at method <;> contradiction

private theorem seekMetadata_cur (P : Nat → Prop) (cur : Option Tid) (file : FileMetadata) :
    Action P cur (Files.gapOnDeviceNodeOrDevtmpfsFile "lseek" file) := by
  unfold Files.gapOnDeviceNodeOrDevtmpfsFile Files.deviceNodeGap; repeat' kcur_step

private theorem seekChoice_cur (P : Nat → Prop) (cur : Option Tid) {tab} (k : KernelData)
    (ctx : Files.Lseek.SearchContext k tab) (w) :
    Action P cur (Files.Lseek.Choice.read k ctx w) := by
  cases w <;> unfold Files.Lseek.Choice.read
  · run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Files.Lseek `LinuxUser.Syscalls.Files.Lseek.Choice.readData))))
    repeat' kcur_step
  · run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Files.Lseek `LinuxUser.Syscalls.Files.Lseek.Choice.readHole))))
    repeat' kcur_step

private theorem searchEffect_cur {P : Nat → Prop} {cur : Option Tid} {origin k : KernelData} {tab}
    (ctx : Files.Lseek.SearchContext k tab) {w} (c : Files.Lseek.Choice k ctx w)
    (hc : k.current = cur) (hav : AvoidRel P origin k) (hl : Space0Layout origin k) (hs : SideKept origin k) :
    From P cur origin (applyEffect (Files.Lseek.effect k ctx c)) := by
  cases c <;> first
    | exact From.effect _ hc hav hl hs
    | exact seekOffset_cur ctx.toFileContext.toDescriptorContext _ hc hav hl hs

private theorem seekSearch_cur {P : Nat → Prop} {cur : Option Tid} {origin k : KernelData} {tab}
    (file : Files.FileContext k tab) (args w)
    (hc : k.current = cur) (hav : AvoidRel P origin k) (hl : Space0Layout origin k) (hs : SideKept origin k) :
    From P cur origin ((privconst% LinuxUser.Syscalls.Files.Lseek
      LinuxUser.Syscalls.Files.Lseek.executeSearch) k file args w) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Files.Lseek `LinuxUser.Syscalls.Files.Lseek.executeSearch))))
  unfold Files.deviceNodeGap
  repeat' first
    | with_reducible apply From.of_action (seekChoice_cur P cur _ _ _)
    | exact searchEffect_cur _ _ hc hav hl hs
    | kcur_from_step

set_option maxHeartbeats 2000000 in
private theorem seekBody_cur (P : Nat → Prop) (cur : Option Tid) (args : Files.Lseek.Arguments) :
    Action P cur (Files.Lseek.execute args) := by
  apply From.action; intro origin
  unfold Files.Lseek.execute Files.deviceNodeGap
  repeat' first
    | (rename_i method; exact From.of_action (seekRoute_cur P cur _ method))
    | with_reducible apply From.of_action (Action.descriptor P cur _ _ _)
    | with_reducible apply From.of_action (seekMetadata_cur P cur _)
    | with_reducible apply seekSearch_cur _ _ _ (by assumption) (by assumption) (by assumption) (by assumption)
    | with_reducible apply seekBasic_cur _ _ _ _ (by assumption) (by assumption) (by assumption) (by assumption)
    | with_reducible apply seekOffset_cur _ _ (by assumption) (by assumption) (by assumption) (by assumption)
    | exact From.effect _ (by assumption) (by assumption) (by assumption) (by assumption)
    | kcur_from_step

theorem lseek {P : Nat → Prop} {k raw answers cpu r} (pk : PrefixData k)
    (ran : Syscalls.execute k 8 raw answers cpu = .ok r) :
    AvoidRel P k r.kernel ∧ SideKept k r.kernel ∧ Walk.NoRestore r.outcome :=
  dispatch_at pk (handler := Handler.returning fun raw =>
      Files.Lseek.execute (Files.Lseek.Arguments.decode raw)) rfl
    (fun body => let res := (Yields.returning raw (seekBody_cur P k.current _)).ok pk rfl body
      ⟨res.2.1, res.2.2.2.1, res.2.2.2.2⟩) ran

/-! ### `mmap` (9), PID 1 with gate args OR peer -/

section Mmap
open LinuxUser.Syscalls.Memory.Mmap

private theorem mapFilePages_side (k : KernelData) (sid : AddressSpaceId) (args : Arguments)
    (file : FileId) (addr : Nat) (wr : Bool) (pop) :
    (installFile k sid args file addr wr pop).kernel.current = k.current ∧
    SideKept k (installFile k sid args file addr wr pop).kernel := by
  have hq : Quiet k (installFile k sid args file addr wr pop).kernel := by
    unfold installFile mapFilePages
    exact ((Quiet.modifySpace _ _ _ (fun space => Quiet.mapRegion_executable space _ _ _)).trans
      (Handlers.syncFile _ _)).trans (Quiet.cow_pages _ _ _ _)
  refine ⟨hq.current, ?_, (Handled.of_quiet hq).ready⟩
  intro hk
  unfold installFile mapFilePages
  have hcopy (s : KernelData) (pg n : Nat) (hs : NoKvmDevice s) :
      NoKvmDevice (s.copyFilePages sid pg n) := by
    have go (m p : Nat) (st : KernelData) (hst : NoKvmDevice st) :
        NoKvmDevice (KernelData.copyFilePages.go sid st p m) := by
      induction m generalizing st p with
      | zero => exact hst
      | succ m ih =>
        simp only [KernelData.copyFilePages.go]
        split <;> try exact hst
        split <;> try exact hst
        split <;> try exact hst
        cases got : st.copyFilePage sid p with
        | none => exact ih _ _ hst
        | some ch =>
          have hch : ch.fileSystem.metadata = st.fileSystem.metadata := by
            unfold KernelData.copyFilePage at got
            simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at got
            obtain ⟨_, _, ⟨_, _⟩, _, rfl⟩ := got; rfl
          exact ih _ _ (NoKvmDevice.of_sameMetadata hch hst)
    unfold KernelData.copyFilePages
    split <;> first | exact hs | exact go _ _ s hs
  exact hcopy _ _ _ (NoKvmDevice.of_sameMetadata (NoKvmDevice.syncFile_meta _ _) hk)

private theorem fileInstall_peer {P : Nat → Prop} (k : KernelData) {sid : AddressSpaceId}
    (hpeer : sid ≠ ⟨0⟩) (args file addr wr pop) :
    (installFile k sid args file addr wr pop).kernel.current = k.current ∧
    AvoidRel P k (installFile k sid args file addr wr pop).kernel ∧
    Space0Layout k (installFile k sid args file addr wr pop).kernel ∧
    SideKept k (installFile k sid args file addr wr pop).kernel := by
  have hside := mapFilePages_side k sid args file addr wr pop
  refine ⟨hside.1, AvoidRel.mapFilePages_peer P k hpeer args file addr wr pop, ?_, hside.2⟩
  unfold installFile mapFilePages
  dsimp only [Effect.returning]
  have hstep1 : Space0Layout k (k.modifySpace sid fun space =>
      space.mapRegion (addr / BackingStore.pageSize)
        { pageCount := Memory.Range.pageCount args.length, permissions := args.permissions,
          kind := fileKind args wr { file := file, index := args.offset.toNat / BackingStore.pageSize } }
        (fun _ => { backing := none })) :=
    Space0Layout.of_sameSpace0 (TwoProcessFrame.modifySpace_peer k hpeer _)
  refine hstep1.trans ((Space0Layout.syncFile _ file).trans ?_)
  exact Space0Layout.of_sameSpace0 (by
    have go (m p : Nat) (st : KernelData) :
        (KernelData.copyFilePages.go sid st p m).space? ⟨0⟩ = st.space? ⟨0⟩ := by
      induction m generalizing st p with
      | zero => rfl
      | succ m ih =>
        simp only [KernelData.copyFilePages.go]
        split <;> try rfl
        split <;> try rfl
        split <;> try rfl
        cases got : st.copyFilePage sid p with
        | none => exact ih _ _
        | some ch =>
          have hch : ch.space? ⟨0⟩ = st.space? ⟨0⟩ := by
            unfold KernelData.copyFilePage at got
            simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at got
            obtain ⟨_, _, ⟨_, _⟩, _, rfl⟩ := got
            exact TwoProcessFrame.modifySpace_peer _ hpeer _
          exact (ih _ _).trans hch
    unfold KernelData.copyFilePages; split <;> first | rfl | exact go _ _ _)

private theorem mapFreshPages_aux {P : Nat → Prop} (k : KernelData) {sid : AddressSpaceId}
    (hpeer : sid ≠ ⟨0⟩) (start count : Nat) (perm : AddressSpace.Permissions)
    (kind : AddressSpace.BackingKind) (down : Bool) :
    (k.mapFreshPages sid start count perm kind down).current = k.current ∧
    AvoidRel P k (k.mapFreshPages sid start count perm kind down) ∧
    Space0Layout k (k.mapFreshPages sid start count perm kind down) ∧
    SideKept k (k.mapFreshPages sid start count perm kind down) := by
  have hmeta : (k.mapFreshPages sid start count perm kind down).current = k.current ∧
      (k.mapFreshPages sid start count perm kind down).fileSystem.metadata = k.fileSystem.metadata ∧
      (k.mapFreshPages sid start count perm kind down).tasks = k.tasks ∧
      (k.mapFreshPages sid start count perm kind down).processes = k.processes ∧
      (k.mapFreshPages sid start count perm kind down).hostFacts = k.hostFacts := by
    unfold KernelData.mapFreshPages KernelData.allocateZeroed KernelData.allocate
      BackingStore.allocate KernelData.modifySpace
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨hmeta.1, AvoidRel.mapFreshPages_peer P k hpeer start count perm kind down,
    Space0Layout.of_sameSpace0 (by
      unfold KernelData.mapFreshPages; exact TwoProcessFrame.modifySpace_peer _ hpeer _),
    SideKept.of_same hmeta.2.1 hmeta.2.2.1 hmeta.2.2.2.1 hmeta.2.2.2.2⟩

private theorem anonymousEffect_peer {P : Nat → Prop} (k : KernelData) {sid : AddressSpaceId}
    (hpeer : sid ≠ ⟨0⟩) (space args)
    (ch : Choice space k.placementFloor args (Form.ofAnonymous args)) :
    (effect k sid space args ch).kernel.current = k.current ∧
    AvoidRel P k (effect k sid space args ch).kernel ∧
    Space0Layout k (effect k sid space args ch).kernel ∧
    SideKept k (effect k sid space args ch).kernel := by
  unfold effect
  split
  · exact ⟨rfl, AvoidRel.refl P _, Space0Layout.refl _, SideKept.refl _⟩
  · cases ch <;> simp only [Choice.resolve, install, Effect.returning] <;>
      repeat' ((try dsimp only) <;> first
        | exact ⟨by first | trivial | rfl, AvoidRel.refl P _, Space0Layout.refl _, SideKept.refl _⟩
        | exact ⟨by first | trivial | rfl, AvoidRel.splitRange_peer P k hpeer ..,
            Space0Layout.of_sameSpace0 (TwoProcessFrame.modifySpace_peer k hpeer _), SideKept.of_same⟩
        | exact ⟨by first | trivial | rfl, AvoidRel.unmapPages_peer P k hpeer ..,
            Space0Layout.of_sameSpace0 (TwoProcessFrame.modifySpace_peer k hpeer _), SideKept.of_same⟩
        | exact mapFreshPages_aux k hpeer ..
        | split)

private theorem mmapChoice_cur (P : Nat → Prop) (cur : Option Tid) (sp minAddr args form) :
    Action P cur (Choice.read sp minAddr args form) := by
  unfold Choice.read; repeat' kcur_step

private theorem failedSelection_peer {P : Nat → Prop} (k : KernelData) {sid : AddressSpaceId}
    (hpeer : sid ≠ ⟨0⟩) (sp args src)
    (ch : Choice sp k.placementFloor args (Form.ofFile args src.waits (src.preUnmapRefused sp k.capMmapFloor args))) {failure}
    (bad : selectFile k sid sp args src ch = .error failure) :
    failure.kernel.current = k.current ∧ AvoidRel P k failure.kernel ∧
    Space0Layout k failure.kernel ∧ SideKept k failure.kernel := by
  cases src <;> cases ch <;> simp only [selectFile, Choice.resolve] at bad
  all_goals repeat' first
    | contradiction
    | (cases bad
       dsimp only [Effect.returning]
       repeat' first
         | exact ⟨by first | trivial | rfl, AvoidRel.refl P _, Space0Layout.refl _, SideKept.refl _⟩
         | exact ⟨by first | trivial | rfl, AvoidRel.splitRange_peer P k hpeer ..,
             Space0Layout.of_sameSpace0 (TwoProcessFrame.modifySpace_peer k hpeer _), SideKept.of_same⟩
         | exact ⟨by first | trivial | rfl, AvoidRel.unmapPages_peer P k hpeer ..,
             Space0Layout.of_sameSpace0 (TwoProcessFrame.modifySpace_peer k hpeer _), SideKept.of_same⟩
         | split)
    | split at bad

private theorem mmapSource_cur (P : Nat → Prop) (cur : Option Tid) (k tab args) :
    Action P cur (Source.resolve k tab args) := by
  unfold Source.resolve Files.deviceNodeGap
  repeat' first
    | with_reducible apply Action.descriptor
    | kcur_step

private theorem population_cur (P : Nat → Prop) (cur : Option Tid) (args limit) :
    Action P cur (PopulatedCount.read args limit) := by
  refine ⟨fun pk hc ran => ?_, fun pk hc ran => ?_⟩
  · unfold PopulatedCount.read at ran
    cases pop : populatesCopies args <;>
      simp only [pop, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at ran
    · cases ran; exact ⟨hc, .refl P _, .refl _, .refl _⟩
    · obtain ⟨a, mid, got, tail⟩ := run_bind_ok ran
      have kept := (Action.answer P cur).ok pk hc got
      cases a <;> try (cases tail; done)
      rename_i pages
      simp only [PopulatedCount] at tail; try dsimp only at tail
      by_cases hok : pages ≤ limit
      · with_unfolding_all rw [dite_eq_left hok] at tail; cases tail; exact kept
      · with_unfolding_all rw [dite_eq_right hok] at tail; cases tail
  · unfold PopulatedCount.read at ran
    cases pop : populatesCopies args <;>
      simp only [pop, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at ran
    · cases ran
    · rcases KWalk.run_bind_error ran with h1 | ⟨a, mid, hgot, tail⟩
      · exact (Action.answer P cur).grew pk hc h1
      · cases a <;> try (cases tail; done)
        rename_i pages
        simp only [PopulatedCount] at tail; try dsimp only at tail
        by_cases hok : pages ≤ limit
        · with_unfolding_all rw [dite_eq_left hok] at tail; cases tail
        · with_unfolding_all rw [dite_eq_right hok] at tail; cases tail

private theorem fileBody_cur (P : Nat → Prop) (cur : Option Tid) (hpeer : cur ≠ some pid1) (args) :
    Action P cur (executeFile args) := by
  apply From.action; intro origin
  unfold executeFile
  repeat' first
    | exact From.effect _ (by assumption) (by assumption) (by assumption) (by assumption)
    | (apply From.effect
       · exact (fileInstall_peer (P := P) _ (by assumption) ..).1.trans (by assumption)
       · exact AvoidRel.trans (by assumption) (fileInstall_peer (P := P) _ (by assumption) ..).2.1
       · exact Space0Layout.trans (by assumption) (fileInstall_peer (P := P) _ (by assumption) ..).2.2.1
       · exact SideKept.trans (by assumption) (fileInstall_peer (P := P) _ (by assumption) ..).2.2.2)
    | (apply From.effect
       · exact (failedSelection_peer (P := P) _ (by assumption) _ _ _ _ (by assumption)).1.trans (by assumption)
       · exact AvoidRel.trans (by assumption) (failedSelection_peer (P := P) _ (by assumption) _ _ _ _ (by assumption)).2.1
       · exact Space0Layout.trans (by assumption) (failedSelection_peer (P := P) _ (by assumption) _ _ _ _ (by assumption)).2.2.1
       · exact SideKept.trans (by assumption) (failedSelection_peer (P := P) _ (by assumption) _ _ _ _ (by assumption)).2.2.2)
    | with_reducible apply From.of_action (mmapSource_cur P cur ..)
    | with_reducible apply From.of_action (population_cur P cur ..)
    | with_reducible apply From.of_action (mmapChoice_cur P cur ..)
    | with_reducible refine From.getPeerTask hpeer (fun _ _ => ?_)
    | kcur_from_step

private theorem withoutDriver_cur {P : Nat → Prop} {cur : Option Tid} {origin k : KernelData} {tab}
    (hpeer : cur ≠ some pid1) (args) (d : Files.DescriptorContext k tab)
    (hc : k.current = cur) (hav : AvoidRel P origin k) (hl : Space0Layout origin k) (hs : SideKept origin k) :
    From P cur origin (executeDriverWithoutMmap args d) := by
  have result (sid : AddressSpaceId) (hsne : sid ≠ ⟨0⟩) (sp) {minimum}
      (ch : Choice sp minimum args .driver) (test : Nat → Option Errno) :
      (ch.resolve k sid test id (fun _ => .returning Errno.ENODEV.result k)).kernel.current = k.current ∧
      AvoidRel P k (ch.resolve k sid test id (fun _ => .returning Errno.ENODEV.result k)).kernel ∧
      Space0Layout k (ch.resolve k sid test id (fun _ => .returning Errno.ENODEV.result k)).kernel ∧
      SideKept k (ch.resolve k sid test id (fun _ => .returning Errno.ENODEV.result k)).kernel := by
    cases ch <;> simp only [Choice.resolve, id_eq, Effect.returning] <;>
      repeat' first
        | exact ⟨by rfl, AvoidRel.refl P _, Space0Layout.refl _, SideKept.refl _⟩
        | exact ⟨by rfl, AvoidRel.splitRange_peer P k hsne ..,
            Space0Layout.of_sameSpace0 (TwoProcessFrame.modifySpace_peer k hsne _), SideKept.of_same⟩
        | exact ⟨by rfl, AvoidRel.unmapPages_peer P k hsne ..,
            Space0Layout.of_sameSpace0 (TwoProcessFrame.modifySpace_peer k hsne _), SideKept.of_same⟩
        | split
  unfold executeDriverWithoutMmap
  repeat' first
    | exact From.effect _ hc hav hl hs
    | (apply From.effect
       · exact (result _ (by assumption) ..).1.trans hc
       · exact hav.trans (result _ (by assumption) ..).2.1
       · exact hl.trans (result _ (by assumption) ..).2.2.1
       · exact hs.trans (result _ (by assumption) ..).2.2.2)
    | with_reducible apply From.of_action (mmapChoice_cur P cur ..)
    | with_reducible refine From.getPeerTask hpeer (fun _ _ => ?_)
    | kcur_from_step

private theorem mmapRoute_noKvm {P : Nat → Prop} {cur : Option Tid} {origin k : KernelData} {tab}
    (d : Files.DescriptorContext k tab) {method}
    (routed : Files.FileOperations.mmapRoute d = .method method) (req)
    (pk : PrefixData k) {f : Option DriverMapping → SysM (BitVec 64)}
    (onNone : From P cur origin (f none)) :
    From P cur origin (method req >>= f) := by
  unfold Files.FileOperations.mmapRoute at routed
  generalize eq : d.openFile.target = target at routed
  cases target <;> try contradiction
  case driver file =>
    injection routed with same; subst method
    cases file with
    | null _ | nsm _ => simpa only [DriverFile.mapping, pure_bind] using onNone
    | kvm object => exact (pk.noKvm.files d.entry.openFileId d.openFile d.openFilePresent object eq).elim

set_option maxHeartbeats 2500000 in
private theorem mmapBody_peer (P : Nat → Prop) (cur : Option Tid) (hpeer : cur ≠ some pid1) (args) :
    Action P cur (Memory.Mmap.execute args) := by
  apply From.action; intro origin
  unfold Memory.Mmap.execute
  repeat' first
    | (apply From.effect
       · exact (anonymousEffect_peer (P := P) _ (by assumption) _ _ _).1.trans (by assumption)
       · exact AvoidRel.trans (by assumption) (anonymousEffect_peer (P := P) _ (by assumption) _ _ _).2.1
       · exact Space0Layout.trans (by assumption) (anonymousEffect_peer (P := P) _ (by assumption) _ _ _).2.2.1
       · exact SideKept.trans (by assumption) (anonymousEffect_peer (P := P) _ (by assumption) _ _ _).2.2.2)
    | with_reducible apply withoutDriver_cur hpeer _ _ (by assumption) (by assumption) (by assumption) (by assumption)
    | with_reducible apply From.of_action (fileBody_cur P cur hpeer _)
    | (rename_i routed
       refine mmapRoute_noKvm _ routed _ (AvoidRel.prefixData (by assumption) (by assumption)) ?_
       dsimp only; apply withoutDriver_cur hpeer _ _ (by assumption) (by assumption) (by assumption) (by assumption))
    | with_reducible apply From.of_action (Action.descriptor P cur ..)
    | with_reducible apply From.of_action (mmapChoice_cur P cur ..)
    | with_reducible refine From.getPeerTask hpeer (fun _ _ => ?_)
    | kcur_from_step

theorem mmap {P : Nat → Prop} {k raw answers cpu r} (pk : PrefixData k)
    (ok : k.current ≠ some pid1 ∨
      Arguments.decode raw = ⟨0x800000000000, 0x1000, 0, 0x100022, 0xffffffffffffffff, 0⟩)
    (ran : Syscalls.execute k 9 raw answers cpu = .ok r) :
    AvoidRel P k r.kernel ∧ SideKept k r.kernel ∧ Walk.NoRestore r.outcome :=
  dispatch_at pk (handler := Handler.returning fun raw =>
      Memory.Mmap.execute (Arguments.decode raw)) rfl
    (fun body => by
      obtain ⟨v, inner, good⟩ := Walk.returning_run body
      rcases ok with hpeer | hgate
      · have res := (mmapBody_peer P k.current hpeer _).ok pk rfl inner
        exact ⟨res.2.1, res.2.2.2, good⟩
      · rw [hgate] at inner
        rw [gate_mmap_body inner]
        exact ⟨.refl P _, .refl _, good⟩) ran

end Mmap

/-! ### `wait4` (61) -/

private theorem selectChild_cur (P : Nat → Prop) (cur : Option Tid) {α : Type}
    (pidOf : α → ProcessId) (first : α) (others : List α) :
    Action P cur (Syscalls.selectChild pidOf first others) := by
  unfold Syscalls.selectChild; repeat' kcur_step

/-- wait4 reads the core-dump flag of a dumping exit through `Wait4.DumpChoice.read` (lean-x86). -/
private theorem dumpChoice_cur (P : Nat → Prop) (cur : Option Tid) :
    Action P cur LinuxUser.Syscalls.Wait4.DumpChoice.read := by
  unfold LinuxUser.Syscalls.Wait4.DumpChoice.read; repeat' kcur_step

private theorem statusWord_cur (P : Nat → Prop) (cur : Option Tid)
    (dumped : Option Bool) (status : ExitStatus) :
    Action P cur ((privconst% LinuxUser.Syscalls.Wait4 LinuxUser.Syscalls.Wait4.statusWord) dumped status) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Wait4 `LinuxUser.Syscalls.Wait4.statusWord))))
  repeat' first
    | with_reducible exact From.of_action (dumpChoice_cur P cur)
    | exact dumpChoice_cur P cur
    | kcur_step

private theorem readUsage_cur (P : Nat → Prop) (cur : Option Tid) :
    Action P cur LinuxUser.Syscalls.Wait4.UsageChoice.read := by
  unfold LinuxUser.Syscalls.Wait4.UsageChoice.read
  repeat' kcur_step

private theorem encodeUsage_length (u : ResourceUsage) :
    ((privconst% LinuxUser.Syscalls.Wait4 LinuxUser.Syscalls.Wait4.encodeUsage) u).length = 144 := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Wait4 `LinuxUser.Syscalls.Wait4.encodeUsage))))
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Wait4 `LinuxUser.Syscalls.Wait4.timeval))))
  simp [littleEndianBytes]

private theorem reapAndRecord_from {P : Nat → Prop} {cur : Option Tid} {origin k : KernelData}
    (hc : k.current = cur) (hav : AvoidRel P origin k) (hl : Space0Layout origin k)
    (hs : SideKept origin k) (child parent : ProcessId) (f : Process → Process)
    (hf : ∀ p, (f p).signalActions = p.signalActions) :
    From P cur origin (setKernel ((k.reapProcess child).modifyProcess parent f)) :=
  From.set
    (by simp only [KernelData.modifyProcess, KernelData.reapProcess]; exact hc)
    (hav.trans ((AvoidRel.reapProcess P k child).trans (AvoidRel.modifyProcess P _ parent f hf)))
    (hl.trans (Space0Layout.of_sameSpace0 (by simp only [KernelData.space?, KernelData.modifyProcess, KernelData.reapProcess])))
    (hs.trans ⟨NoKvmDevice.of_sameMetadata (by simp only [KernelData.modifyProcess, KernelData.reapProcess]),
      ReadyKept.trans (Handled.reap k child).ready (ReadyKept.modifyProcess _ parent f hf)⟩)

set_option maxHeartbeats 1600000 in
theorem doWait_cur (P : Nat → Prop) (cur : Option Tid) (origin : KernelData)
    (target : WaitTarget) (address usage : BitVec 64) (nohang : Bool)
    (okStatus : cur ≠ some pid1 ∨ address = 0 ∨ ∀ i < 4, ¬ P (address.toNat + i))
    (okUsage : cur ≠ some pid1 ∨ usage = 0 ∨ ∀ i < 144, ¬ P (usage.toNat + i)) :
    Ends P cur origin ((privconst% LinuxUser.Syscalls.Wait4 LinuxUser.Syscalls.Wait4.doWait)
      target address usage nohang) := by
  have hbrEnds {c : Prop} [Decidable c] {yes no : SysM Outcome}
      (hl : c → Ends P cur origin yes) (hr : ¬ c → Ends P cur origin no) :
      Ends P cur origin (if c then yes else no) := by split; exact hl ‹_›; exact hr ‹_›
  have hbrFrom {α : Type} {c : Prop} [Decidable c] {yes no : SysM α}
      (hl : c → From P cur origin yes) (hr : ¬ c → From P cur origin no) :
      From P cur origin (if c then yes else no) := by split; exact hl ‹_›; exact hr ‹_›
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Wait4 `LinuxUser.Syscalls.Wait4.doWait))))
  repeat' first
    | exact reapAndRecord_from (by assumption) (by assumption) (by assumption) (by assumption) _ _ _ (fun _ => rfl)
    | with_reducible apply From.of_action (selectChild_cur P cur ..)
    | with_reducible exact From.of_action (readUsage_cur P cur)
    | with_reducible apply From.of_action (statusWord_cur P cur ..)
    | (apply From.of_action
       apply Action.write32
       rcases okStatus with hne | hz | hd
       · exact .inl hne
       · have hne0 : (address != 0) = true := by assumption
         simp [hz] at hne0
       · exact .inr hd)
    | (apply From.of_action
       apply Action.write
       rcases okUsage with hne | hz | hd
       · exact .inl hne
       · have hne0 : (usage != 0) = true := by assumption
         simp [hz] at hne0
       · exact .inr fun i hi => hd i (by rw [encodeUsage_length] at hi; exact hi))
    | with_reducible refine hbrEnds (fun _ => ?_) (fun _ => ?_)
    | with_reducible refine hbrFrom (fun _ => ?_) (fun _ => ?_)
    | kcur_ends_step
    | kcur_from_step

theorem wait4 {P : Nat → Prop} {k raw answers cpu r} (pk : PrefixData k)
    (okStatus : k.current ≠ some pid1 ∨ raw.arg2 = 0 ∨ ∀ i < 4, ¬ P (raw.arg2.toNat + i))
    (okUsage : k.current ≠ some pid1 ∨ raw.arg4 = 0 ∨ ∀ i < 144, ¬ P (raw.arg4.toNat + i))
    (ran : Syscalls.execute k 61 raw answers cpu = .ok r) :
    AvoidRel P k r.kernel ∧ SideKept k r.kernel ∧ Walk.NoRestore r.outcome := by
  refine dispatch_at pk (handler := fun raw => growingStacks (Wait4.execute raw)) rfl
    (fun body => Ends.growing (fun origin => ?_) pk rfl body) ran
  unfold Wait4.execute
  repeat' first
    | with_reducible exact doWait_cur P k.current origin _ _ _ _ okStatus okUsage
    | kcur_ends_step
    | kcur_from_step

/-! ### `kill` (62) -/

private theorem discardStop_from {P : Nat → Prop} {cur : Option Tid} {origin k : KernelData}
    (hc : k.current = cur) (hav : AvoidRel P origin k) (hl : Space0Layout origin k)
    (hs : SideKept origin k) (pid : ProcessId) (f : Process → Process)
    (hf : ∀ p, (f p).signalActions = p.signalActions) (g : Tid → Task → Task)
    (hsp : ∀ i t, (g i t).space = t.space) (hft : ∀ i t, (g i t).fileTable = t.fileTable)
    (hgrp : ∀ i t, (g i t).process = t.process) (hsec : ∀ i t, (g i t).seccompFilters = t.seccompFilters)
    (hrsq : ∀ i t, (g i t).rseq = t.rseq) (hnot : ∀ i t, (g i t).rseqNotify = t.rseqNotify)
    (hph : ∀ i t, (g i t).phase = t.phase) (hflt : ∀ i t, (g i t).signalFault = t.signalFault) :
    From P cur origin (setKernel { k.modifyProcess pid f with tasks := (k.modifyProcess pid f).tasks.map g }) :=
  From.set
    (by simp only [KernelData.modifyProcess]; exact hc)
    (hav.trans ((AvoidRel.modifyProcess P k pid f hf).trans
      (AvoidRel.mapTasks_samePhase P _ g hsp hsec hrsq hnot hph)))
    (hl.trans (Space0Layout.of_sameSpace0 (by simp only [KernelData.space?, KernelData.modifyProcess])))
    (hs.trans ⟨NoKvmDevice.of_sameMetadata (by simp only [KernelData.modifyProcess]),
      (ReadyKept.modifyProcess k pid f hf).trans
        (Handled.mapTasks _ g hsp hft hgrp hph hrsq (filters := hsec) (fault := hflt)).ready⟩)

theorem discardStop_cur (P : Nat → Prop) (cur : Option Tid) (pid : ProcessId) (signal : Nat) :
    Action P cur (SendSignal.discardInitStop pid signal) := by
  apply From.action; intro origin
  unfold SendSignal.discardInitStop
  refine From.branch _ _ _ (From.of_action (Action.ret P cur false)) ?_
  refine From.getContext _ (fun ctx _ hc hav hl hs => ?_)
  refine From.branch _ _ _ (From.of_action (Action.ret P cur false)) ?_
  refine From.seq (discardStop_from hc hav hl hs pid
    (fun p => { p with sharedPending := p.sharedPending.filter (fun i => i.number != Signal.SIGCONT) })
    (fun _ => rfl)
    (fun _ t => if t.process == pid then { t with pendingSignals := t.pendingSignals.filter (fun i => i.number != Signal.SIGCONT) } else t)
    (fun _ _ => by split <;> rfl) (fun _ _ => by split <;> rfl)
    (fun _ _ => by split <;> rfl) (fun _ _ => by split <;> rfl)
    (fun _ _ => by split <;> rfl) (fun _ _ => by split <;> rfl)
    (fun _ _ => by split <;> rfl) (fun _ _ => by split <;> rfl))
    (fun _ => From.of_action (Action.ret P cur true))

theorem sendAction_cur (P : Nat → Prop) (cur : Option Tid) (group : Process) (signal : Nat) :
    Action P cur (SendSignal.action group signal) := by
  unfold SendSignal.action; repeat' kcur_step

theorem sendIgnored_cur (P : Nat → Prop) (cur : Option Tid) (k pid blocked action signal) :
    Action P cur (SendSignal.ignored k pid blocked action signal) := by
  unfold SendSignal.ignored; repeat' kcur_step

theorem queueEntry_cur (P : Nat → Prop) (cur : Option Tid) (sender senderTgid target receiver signal code) :
    Action P cur (SendSignal.queueEntry sender senderTgid target receiver signal code) := by
  -- lean-x86: the queue allocation answer is `SendSignal.QueueAllocation.read`.
  unfold SendSignal.queueEntry SendSignal.QueueAllocation.read readSucceedsOr; repeat' kcur_step

/-- The reply's answer for a PID outside the model (lean-x86). -/
private theorem killChoice_cur (P : Nat → Prop) (cur : Option Tid) (signal known capable) :
    Action P cur (Kill.ExternalChoice.read? signal known capable) := by
  unfold Kill.ExternalChoice.read?; repeat' kcur_step

set_option maxHeartbeats 3000000 in
private theorem killBody_cur {P : Nat → Prop} {cur : Option Tid} {origin : KernelData}
    (ready : Files.DeliveryReady origin) (raw : RawArguments) :
    Ends P cur origin (Kill.execute raw) := by
  unfold Kill.execute
  repeat' first
    | (apply From.set
       · first
           | exact (AvoidRel.wakeForSignal_current ..).trans ‹KernelData.current _ = cur›
           | (rename_i heq; have h := AvoidRel.wakeForSignal_current (k := _) (pid := _) (t := _) (sig := _);
              rw [heq] at h; exact h.trans ‹KernelData.current _ = cur›)
       · refine AvoidRel.trans (by assumption) ?_
         refine AvoidRel.trans ?_ (AvoidRel.modifyProcess P _ _ _ (fun _ => rfl))
         first
           | exact AvoidRel.wakeForSignal P ..
           | exact AvoidRel.wakeForSignal_eq (by assumption)
       · exact Space0Layout.trans (by assumption) (Space0Layout.of_sameSpace0 (by
           first
             | (unfold KernelData.wakeForSignal; dsimp only [Id.run, pure, bind]; repeat' first | rfl | split)
             | (rename_i heq
                have hsp : ∀ k0 pid0 t0 sig0, (k0.wakeForSignal pid0 t0 sig0).1.spaces = k0.spaces := by
                  intro k0 pid0 t0 sig0; unfold KernelData.wakeForSignal; dsimp only [Id.run, pure, bind]
                  repeat' first | rfl | split
                have h := hsp _ _ _ _; rw [heq] at h; simp [KernelData.space?, KernelData.modifyProcess, h])))
       · refine SideKept.trans (by assumption) ⟨?_, ?_⟩
         · first
             | exact NoKvmDevice.of_sameMetadata (AvoidRel.wakeForSignal_meta ..)
             | (rename_i heq; have h := AvoidRel.wakeForSignal_meta (k := _) (pid := _) (t := _) (sig := _)
                rw [heq] at h; exact NoKvmDevice.of_sameMetadata h)
         · refine ReadyKept.trans ?_ (ReadyKept.modifyProcess _ _ _ (fun _ => rfl))
           first
             | exact (Handled.wake ..).ready
             | exact (Handled.wake_eq (by assumption)).ready)
    | (apply From.of_action; apply Action.modifyProcess; intro _; rfl)
    | exact Ends.fatal ready _ _
    | with_reducible apply From.of_action (discardStop_cur P cur ..)
    | with_reducible apply From.of_action (sendAction_cur P cur ..)
    | with_reducible apply From.of_action (sendIgnored_cur P cur ..)
    | with_reducible apply From.of_action (queueEntry_cur P cur ..)
    | with_reducible apply From.of_action (killChoice_cur P cur ..)
    | kcur_ends_step
    | kcur_from_step

theorem kill {P : Nat → Prop} {k raw answers cpu r} (pk : PrefixData k)
    (ready : Files.DeliveryReady k) (ran : Syscalls.execute k 62 raw answers cpu = .ok r) :
    AvoidRel P k r.kernel ∧ SideKept k r.kernel ∧ Walk.NoRestore r.outcome :=
  dispatch_at pk (handler := Kill.execute) rfl
    (fun body => let res := (killBody_cur ready raw).ok pk rfl (.refl P _) (.refl _) (.refl _) body
      ⟨res.1, res.2.2.1, res.2.2.2⟩) ran

/-! ### `connect` (42) -/

section Connect
open LinuxUser.Syscalls.Socket

theorem vsockSetState_cur (P : Nat → Prop) (cur : Option Tid) (id st) :
    Action P cur ((privconst% LinuxUser.Syscalls.Socket.Vsock
      LinuxUser.Syscalls.Socket.Vsock.setState) id st) :=
  Action.update _ (fun _ => rfl) (fun k _ _ => AvoidRel.setSocket_vsock P k id st)
    (fun _ _ _ => Space0Layout.of_sameSpace0 rfl) (fun _ => SideKept.of_same)

/-- lean-x86 emits every socket's output through `Network.emit`. -/
theorem inetEmit_cur (P : Nat → Prop) (cur : Option Tid) (id out) :
    Action P cur (Network.emit id out) :=
  ⟨by rintro _ _ _ _ hc ⟨⟩; exact ⟨hc, .refl P _, .refl _, .refl _⟩, by rintro _ _ _ _ _ _ _ ⟨⟩⟩

local macro "kcur_vsock_step" : tactic => `(tactic|
  (try simp only [Bool.false_eq_true, ite_false, ite_true, pure_bind]) <;> first
  | with_reducible apply vsockSetState_cur
  | with_reducible apply inetEmit_cur
  | kcur_yields_step
  | kcur_step)

set_option maxHeartbeats 1800000 in
private theorem vsockConnect_cur (P : Nat → Prop) (cur : Option Tid) (fd id sock st bytes nonblocking) :
    Yields P cur (Vsock.connect fd id sock st bytes nonblocking) Walk.NoRestore := by
  unfold Vsock.connect
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Socket.Vsock `LinuxUser.Syscalls.Socket.Vsock.awaitConnection))))
  repeat' kcur_vsock_step

set_option maxHeartbeats 1900000 in
private theorem connectBody_cur (P : Nat → Prop) (cur : Option Tid) (origin : KernelData)
    (args : Connect.Arguments) : Ends P cur origin (Connect.execute args) := by
  unfold Connect.execute
  repeat' ((try dsimp only) <;>
    (try simp only [pure_bind]) <;> first
    | with_reducible exact Ends.of_yields (vsockConnect_cur P cur ..)
    | with_reducible refine Ends.bind_pure (Ends.of_yields (vsockConnect_cur P cur ..))
    | with_reducible apply Ends.returns
    | ((with_reducible apply Ends.stop); intro _ _ _ _; nofun)
    | (rw [‹LinuxUser.Socket.protocolState _ = .vsock _›])
    | refine Ends.socket_case _ (fun _ => ?_) (fun _ _ _ kind => ?_)
    | exact From.of_action (Action.openDescription P cur _)
    | refine Ends.seq (From.of_action (Action.openDescription P cur _)) (fun _ => ?_)
    | refine Ends.seq (From.of_action (Action.readBytes P cur _ _)) (fun _ => ?_)
    | refine Ends.seq (From.of_action (Action.branch _ _ _ (Action.ret P cur _) (Action.readBytes P cur _ _))) (fun _ => ?_)
    | refine Ends.seq (From.of_action (Action.errors P cur _)) (fun _ => ?_)
    | kcur_ends_step
    | kcur_from_step)

theorem connect {P : Nat → Prop} {k raw answers cpu r} (pk : PrefixData k)
    (ran : Syscalls.execute k 42 raw answers cpu = .ok r) :
    AvoidRel P k r.kernel ∧ SideKept k r.kernel ∧ Walk.NoRestore r.outcome :=
  dispatch_at pk (handler := fun raw =>
      growingStacks (Connect.execute (Connect.Arguments.decode raw))) rfl
    (fun body => Ends.growing (fun origin => connectBody_cur P k.current origin _) pk rfl body) ran

end Connect

/-! ### `close` (3) and `dup2` (33) -/

theorem releaseOpenFileChecked_side {k u : KernelData} {file : OpenFileId} {es : List Event}
    (old : OnlyVsockSockets k) (run : k.releaseOpenFileCheckedE file = .ok (u, es)) :
    SideKept k u := by
  have hq := Quiet.releaseChecked old run
  refine ⟨?_, (Handled.of_quiet hq).ready⟩
  have hrelMeta (s : KernelData) (f : OpenFileId) :
      (VM.releasedFileResources s f).fileSystem.metadata = s.fileSystem.metadata := by
    unfold VM.releasedFileResources
    dsimp only
    have hvm (x : KernelData) (vm : KvmVmId) :
        (x.releaseKvmVmIrqfds vm).fileSystem.metadata = x.fileSystem.metadata := by
      unfold KernelData.releaseKvmVmIrqfds
      split
      · rfl
      · refine (?_ : (List.foldl _ x _).fileSystem.metadata = x.fileSystem.metadata)
        apply List.foldlRecOn (motive := fun (y : KernelData) => y.fileSystem.metadata = x.fileSystem.metadata) _ _ rfl
        intro y prev reg _
        dsimp only
        have hc : (y.consumeEventfdCounter reg.openFileId).2.fileSystem.metadata = y.fileSystem.metadata := by
          unfold KernelData.consumeEventfdCounter; repeat' first | rfl | split
        split <;> exact hc.trans prev
    have hdrv : (s.releaseDriverFile f).fileSystem.metadata = s.fileSystem.metadata := by
      unfold KernelData.releaseDriverFile
      repeat' first | exact hvm s _ | rfl | split
    have href : ((s.releaseDriverFile f).releaseDriverReferences f).fileSystem.metadata =
        (s.releaseDriverFile f).fileSystem.metadata := by
      have h1 (x : KernelData) : (x.releaseEventfdIrqfd f).fileSystem.metadata = x.fileSystem.metadata := by
        unfold KernelData.releaseEventfdIrqfd
        exact List.foldlRecOn (motive := fun (y : KernelData) => y.fileSystem.metadata = x.fileSystem.metadata) _ _ rfl
          (fun _ prev _ _ => prev)
      have h2 (x : KernelData) : (x.releaseEventfdIoeventfds f).fileSystem.metadata = x.fileSystem.metadata := by
        unfold KernelData.releaseEventfdIoeventfds
        exact List.foldlRecOn (motive := fun (y : KernelData) => y.fileSystem.metadata = x.fileSystem.metadata) _ _ rfl
          (fun _ prev _ _ => prev)
      unfold KernelData.releaseDriverReferences
      repeat' first | exact (h2 _).trans (h1 _) | rfl | split
    have hbase := href.trans hdrv
    unfold KernelData.dropUnopenedPipes
    repeat' first | exact hbase | split
  obtain ⟨-, rfl, -⟩ := KernelData.releaseOpenFileCheckedE_ok run
  rw [KernelData.releaseOpenFile_eq]
  split
  · exact id
  · split <;> exact NoKvmDevice.of_sameMetadata (hrelMeta k file)

theorem close {P : Nat → Prop} {k raw answers cpu r} (pk : PrefixData k)
    (ran : Syscalls.execute k 3 raw answers cpu = .ok r) :
    AvoidRel P k r.kernel ∧ SideKept k r.kernel ∧ Walk.NoRestore r.outcome := by
  refine dispatch_at pk (handler := Handler.returning fun raw =>
      Files.Close.execute (Files.Close.Arguments.decode raw)) rfl (fun body => ?_) ran
  obtain ⟨v, inner, good⟩ := Walk.returning_run body
  refine ⟨?_, ?_, good⟩
  · rcases Files.close_run_release _ inner with same | ⟨table, fd, file, events, released⟩
    · rw [same]; exact .refl P _
    · exact (AvoidRel.of_same).trans (AvoidRel.releaseOpenFileChecked released)
  · rcases Files.close_run_release _ inner with same | ⟨table, fd, file, events, released⟩
    · rw [same]; exact .refl _
    · exact (SideKept.of_same (u := k.modifyFileTable table (·.erase fd))).trans
        (releaseOpenFileChecked_side (old := fun id s h => pk.sockets id s h) released)

theorem dup2 {P : Nat → Prop} {k raw answers cpu r} (pk : PrefixData k)
    (ran : Syscalls.execute k 33 raw answers cpu = .ok r) :
    AvoidRel P k r.kernel ∧ SideKept k r.kernel ∧ Walk.NoRestore r.outcome := by
  refine dispatch_at pk (handler := Handler.returning fun raw =>
      Files.Dup2.execute (Files.Dup2.Arguments.decode raw)) rfl (fun body => ?_) ran
  obtain ⟨v, inner, good⟩ := Walk.returning_run body
  rcases Installs.dup2_run _ inner with same | ⟨table, caller, d, _, _, _, hrep⟩
  · rw [same]; exact ⟨.refl P _, .refl _, good⟩
  · rcases hrep with hk | ⟨released, es, hrel⟩
    · rw [hk]; exact ⟨AvoidRel.of_same, SideKept.of_same, good⟩
    · exact ⟨(AvoidRel.of_same).trans (AvoidRel.releaseOpenFileChecked hrel),
        (SideKept.of_same (u := k.modifyFileTable caller.fileTable
          (fun x => x.insert (Files.Dup2.Arguments.decode raw).newDescriptor.toNat
            { openFileId := d.entry.openFileId, closeOnExec := false }))).trans
          (releaseOpenFileChecked_side (old := fun id s h => pk.sockets id s h) hrel), good⟩

/-! ### `socket` (41), `pipe2` (293), `arch_prctl` (158) -/

private theorem sockCreate_vsock (P : Nat → Prop) (cur : Option Tid)
    (args : Socket.Create.Arguments) (hvsock : args.family = LinuxUser.Socket.AF_VSOCK) :
    Yields P cur (Socket.Create.sockCreate args)
      (fun res => ∀ s, res = .ok s → ∃ st, s.protocolState = .vsock st) := by
  -- lean-x86 models AF_VSOCK only: another family is a gap.
  unfold Socket.Create.sockCreate
  have hlt : ¬ (args.family ≥ LinuxUser.Socket.AF_MAX) := by
    rw [hvsock]; decide
  have hvs : (args.family != LinuxUser.Socket.AF_VSOCK) = false := by
    rw [hvsock]; decide
  simp only [hlt, ↓reduceIte, hvs, Bool.false_eq_true]
  repeat' first
    | (apply Yields.ret; intro _ h; cases h; done)
    | (apply Yields.ret; intro _ h; cases h; exact ⟨.unconnected, rfl⟩)
    | ((with_reducible apply Yields.stop); intro _ _ _ _; nofun)
    | with_reducible apply Yields.branch
    | with_reducible refine Yields.bind ?_ (fun _ => ?_)
    | kcur_step

private theorem installOpenFile_fields (k : KernelData) (t : FileTableId) (fd : DescriptorNumber)
    (f : OpenFile) (c : Bool) :
    (k.installOpenFile t fd f c).current = k.current ∧
    (k.installOpenFile t fd f c).spaces = k.spaces ∧
    (k.installOpenFile t fd f c).fileSystem = k.fileSystem ∧
    (k.installOpenFile t fd f c).tasks = k.tasks ∧
    (k.installOpenFile t fd f c).processes = k.processes ∧
    (k.installOpenFile t fd f c).hostFacts = k.hostFacts := by
  unfold KernelData.installOpenFile KernelData.modifyFileTable
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem socketInstall_set {P : Nat → Prop} {cur : Option Tid} {origin k : KernelData}
    (hc : k.current = cur) (hav : AvoidRel P origin k) (hl : Space0Layout origin k)
    (hs : SideKept origin k) (sock : LinuxUser.Socket)
    (t : FileTableId) (fd : DescriptorNumber) (f : OpenFile) (c : Bool)
    (hnk : ∀ o, f.target ≠ .driver (.kvm o)) :
    From P cur origin (setKernel
      (({ k with sockets := (k.sockets.allocate sock).2 } : KernelData).installOpenFile t fd f c)) := by
  -- lean-x86 models AF_VSOCK sockets only.
  have hvs : ∃ st, sock.protocolState = .vsock st := by
    cases h : sock.protocolState; exact ⟨_, rfl⟩
  have hf := installOpenFile_fields { k with sockets := (k.sockets.allocate sock).2 } t fd f c
  refine From.set (hf.1.trans hc)
    (hav.trans ((AvoidRel.allocateSocket_vsock P k sock hvs).trans
      (AvoidRel.installOpenFile _ t fd f c hnk)))
    (hl.trans (Space0Layout.of_sameSpace0 (by simp only [KernelData.space?, hf.2.1])))
    (hs.trans (SideKept.of_same (congrArg FileSystem.metadata hf.2.2.1)
      hf.2.2.2.1 hf.2.2.2.2.1 hf.2.2.2.2.2))

theorem socket {P : Nat → Prop} {k raw answers cpu r} (pk : PrefixData k)
    (hvsock : (Socket.Create.Arguments.decode raw).family = LinuxUser.Socket.AF_VSOCK)
    (ran : Syscalls.execute k 41 raw answers cpu = .ok r) :
    AvoidRel P k r.kernel ∧ SideKept k r.kernel ∧ Walk.NoRestore r.outcome := by
  -- lean-x86: the entry point is `Socket.Create.execute`.
  refine dispatch_at pk (handler := Handler.returning fun raw =>
      Socket.Create.execute (Socket.Create.Arguments.decode raw)) rfl (fun body => ?_) ran
  have hact : Action P k.current (Socket.Create.execute (Socket.Create.Arguments.decode raw)) := by
    have hy : Yields P k.current (Socket.Create.execute (Socket.Create.Arguments.decode raw)) (fun _ => True) := by
      unfold Socket.Create.execute
      refine Yields.branch _ _ _ (Yields.ret _ trivial) ?_
      refine Yields.bind_post (sockCreate_vsock P k.current _ hvsock) (fun res _ => ?_)
      refine Yields.of_action ?_
      apply From.action; intro origin
      repeat' first
        | (refine socketInstall_set (by assumption) (by assumption) (by assumption) (by assumption) _
            _ _ _ _ (fun _ => by nofun))
        | with_reducible apply From.of_action (Action.limit ..)
        | with_reducible apply From.of_action (Action.reservation ..)
        | with_reducible apply From.of_action (Action.discarded (Action.orGap ..))
        | with_reducible refine From.seq (From.of_action (Action.discarded (Action.orGap ..))) (fun _ => ?_)
        | kcur_from_step
    exact ⟨fun pk' hc ran' => let q := hy.ok pk' hc ran'; ⟨q.1, q.2.1, q.2.2.1, q.2.2.2.1⟩, hy.grew⟩
  have res := (Yields.returning raw hact).ok pk rfl body
  exact ⟨res.2.1, res.2.2.2.1, res.2.2.2.2⟩

/-- The pipe's allocation answer (lean-x86). -/
private theorem pipeAllocation_cur (P : Nat → Prop) (cur : Option Tid) :
    Action P cur Pipe.Allocation.read := by
  unfold Pipe.Allocation.read; repeat' kcur_step

private theorem pipeBody_cur (P : Nat → Prop) (cur : Option Tid) (fildes : BitVec 64) (flags : BitVec 32)
    (ok : cur ≠ some pid1 ∨ ∀ i < 8, ¬ P (fildes.toNat + i)) :
    Action P cur (Pipe.create fildes flags) := by
  unfold Pipe.create
  repeat' first
    | (apply Action.write
       rcases ok with hne | hdisj
       · exact .inl hne
       · exact .inr fun i hi => hdisj i (by
           simp only [List.length_append, littleEndianBytes, List.length_map, List.length_range,
             Pipe.resultSize] at hi; omega))
    | with_reducible apply Action.limit
    | with_reducible apply Action.reservation
    | with_reducible exact pipeAllocation_cur P cur
    | (with_reducible apply Action.loop; intro _ _
       refine Action.bind (Action.update _ (fun _ => rfl)
         (fun k _ _ => AvoidRel.installOpenFile k _ _ _ _ (fun _ => by nofun))
         (fun _ _ _ => Space0Layout.of_sameSpace0 rfl) (fun _ => SideKept.of_same))
         (fun _ => Action.ret P cur _))
    | (apply Action.update; intro _; rfl; intro _ _ _; exact AvoidRel.of_same;
       intro _ _ _; exact Space0Layout.of_sameSpace0 rfl; intro _; exact SideKept.of_same)
    | kcur_step

theorem pipe2 {P : Nat → Prop} {k raw answers cpu r} (pk : PrefixData k)
    (ok : k.current ≠ some pid1 ∨ ∀ i < 8, ¬ P (raw.arg1.toNat + i))
    (ran : Syscalls.execute k 293 raw answers cpu = .ok r) :
    AvoidRel P k r.kernel ∧ SideKept k r.kernel ∧ Walk.NoRestore r.outcome :=
  dispatch_at pk (handler := Handler.returning fun raw =>
      growingStacks (Pipe.create raw.arg1 (raw.arg2.setWidth 32))) rfl
    (fun body => by
      obtain ⟨v, inner, good⟩ := Walk.returning_run body
      have res := growing_action (pipeBody_cur P k.current _ _ ok) pk rfl inner
      exact ⟨res.1, res.2, good⟩) ran

/-- The reply's choice for a result's store (lean-x86): no answer left, or `EFAULT`. -/
private theorem archStoreChoice_cur (P : Nat → Prop) (cur : Option Tid) :
    Action P cur ArchPrctl.StoreChoice.read := by
  unfold ArchPrctl.StoreChoice.read; repeat' kcur_step

private theorem archStore_peer (P : Nat → Prop) (cur : Option Tid) (hpeer : cur ≠ some pid1)
    (addr val : BitVec 64) : Action P cur (ArchPrctl.store addr val) := by
  unfold ArchPrctl.store
  repeat' first
    | with_reducible apply Action.putUser P cur _ _ (.inl hpeer)
    | with_reducible exact archStoreChoice_cur P cur
    | kcur_step

private theorem archShstk_peer (P : Nat → Prop) (cur : Option Tid) (hpeer : cur ≠ some pid1)
    (opt : BitVec 32) (feat : BitVec 64) : Action P cur (ArchPrctl.shstkPrctl opt feat) := by
  unfold ArchPrctl.shstkPrctl
  repeat' first
    | with_reducible apply archStore_peer P cur hpeer
    | with_reducible exact Action.modifyCurrentTask_fields P cur _ (fun _ => rfl) (fun _ => rfl)
    | kcur_step

private theorem archModifyEntry_peer (P : Nat → Prop) (cur : Option Tid) (hpeer : cur ≠ some pid1)
    (f : Machine.ThreadContext → Except Stop Machine.ThreadContext)
    (hno : ∀ ctx sp st ct rm, f ctx ≠ .error (.input (.grewStack sp st ct rm))) :
    Action P cur (modifyEntryContext f) := by
  unfold modifyEntryContext getEntryContext
  refine Action.bind (Action.bind (Action.entry P cur) (fun _ => Action.ret P cur _)) (fun old => ?_)
  cases hf : f old with
  | error e =>
    refine Action.bind (Action.stop P cur e (fun sp st ct rm h => hno old sp st ct rm (h ▸ hf))) (fun _ => ?_)
    exact Action.modifyPeerTask P hpeer _ (fun _ => rfl) (fun _ h => h) (fun _ h => h)
      (fun _ _ h => h) (fun _ _ => by nofun) (fun _ _ _ _ => by nofun) (fun _ _ _ _ hw => by cases hw)
  | ok next =>
    refine Action.bind (Action.ret P cur next) (fun _ => ?_)
    exact Action.modifyPeerTask P hpeer _ (fun _ => rfl) (fun _ h => h) (fun _ h => h)
      (fun _ _ h => h) (fun _ _ => by nofun) (fun _ _ _ _ => by nofun) (fun _ _ _ _ hw => by cases hw)

private theorem archBody_peer (P : Nat → Prop) (cur : Option Tid) (hpeer : cur ≠ some pid1)
    (opt : BitVec 32) (arg2 : BitVec 64) : Action P cur (ArchPrctl.execute opt arg2) := by
  unfold ArchPrctl.execute getEntryContext ArchPrctl.getBase
  repeat' first
    | (with_reducible apply archModifyEntry_peer P cur hpeer _ (fun _ _ _ _ _ h => by
         unfold ArchPrctl.loadNullWithBase at h
         repeat' first | (simp only [bind, Except.bind, pure, Except.pure] at h; cases h) | cases h | split at h))
    | with_reducible apply archStore_peer P cur hpeer
    | with_reducible apply archShstk_peer P cur hpeer
    | kcur_step

theorem arch_prctl {P : Nat → Prop} {k raw answers cpu r} (pk : PrefixData k)
    (hpeer : k.current ≠ some pid1)
    (ran : Syscalls.execute k 158 raw answers cpu = .ok r) :
    AvoidRel P k r.kernel ∧ SideKept k r.kernel ∧ Walk.NoRestore r.outcome :=
  dispatch_at pk (handler := Handler.returning fun raw =>
      growingStacks (ArchPrctl.execute (raw.arg1.setWidth 32) raw.arg2)) rfl
    (fun body => by
      obtain ⟨v, inner, good⟩ := Walk.returning_run body
      have res := growing_action (archBody_peer P k.current hpeer _ _) pk rfl inner
      exact ⟨res.1, res.2, good⟩) ran

/-! ### `open` (2) -/

private theorem openResources_cur (P : Nat → Prop) (cur : Option Tid) :
    Action P cur Files.Open.Resources.read := by
  unfold Files.Open.Resources.read; repeat' kcur_step

private theorem openTag_cur (P : Nat → Prop) (cur : Option Tid) :
    Action P cur Files.Open.FailurePacketTag.read := by
  unfold Files.Open.FailurePacketTag.read; repeat' kcur_step

private theorem openTruncFail_cur (P : Nat → Prop) (cur : Option Tid) (k rs req res path cop file md target err st) :
    Action P cur ((privconst% LinuxUser.Syscalls.Files.Open
      LinuxUser.Syscalls.Files.Open.Choice.decodeTruncationFailure) k rs req res path cop file md target err st) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Files.Open `LinuxUser.Syscalls.Files.Open.Choice.decodeTruncationFailure))))
  repeat' kcur_step

private theorem openDecodeAfter_cur (P : Nat → Prop) (cur : Option Tid) (k rs req res path cop err) :
    Action P cur ((privconst% LinuxUser.Syscalls.Files.Open
      LinuxUser.Syscalls.Files.Open.Choice.decodeAfterLookup) k rs req res path cop err) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Files.Open `LinuxUser.Syscalls.Files.Open.Choice.decodeAfterLookup))))
  repeat' first | with_reducible apply openTruncFail_cur | kcur_step

private theorem openChoice_cur (P : Nat → Prop) (cur : Option Tid) (k rs req) :
    Action P cur (Files.Open.Choice.read k rs req) := by
  unfold Files.Open.Choice.read
  repeat' first
    | with_reducible apply openDecodeAfter_cur
    | with_reducible exact openTag_cur P cur
    | kcur_step

private theorem openEffect_avoid {P : Nat → Prop} {k : KernelData} {rs : Files.Open.Resources}
    {req : Files.Open.Request} (noKvm : NoKvmDevice k) (choice : Files.Open.Choice k rs req) :
    (Files.Open.effect k rs req choice).kernel.current = k.current ∧
    AvoidRel P k (Files.Open.effect k rs req choice).kernel ∧
    Space0Layout k (Files.Open.effect k rs req choice).kernel ∧
    SideKept k (Files.Open.effect k rs req choice).kernel := by
  cases choice with
  | openedExisting res path cop file md hlookup hafter target openedK hopen =>
    obtain ⟨rfl, hnotKvm⟩ := NoKvmDevice.openTarget noKvm (NoKvmDevice.openLookup_found hlookup) hopen
    simp only [Files.Open.effect]
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Files.Open `LinuxUser.Syscalls.Files.Open.truncateOnOpen))))
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Files.Open `LinuxUser.Syscalls.Files.Open.installOpen))))
    split
    · have hq := Opens.Quiet.truncate openedK file 0 rs.credentials
      refine ⟨hq.current, (AvoidRel.truncateFile P openedK file 0 rs.credentials).trans
          (AvoidRel.installOpenFile _ _ _ _ _ hnotKvm),
        Space0Layout.truncateFile openedK file 0 rs.credentials,
        ⟨fun hk => NoKvmDevice.truncateFile hk,
          ReadyKept.trans (Handled.of_quiet hq).ready ReadyKept.same⟩⟩
    · refine ⟨rfl, AvoidRel.installOpenFile openedK _ _ _ _ hnotKvm,
        Space0Layout.refl _, SideKept.of_same⟩
  | created res path cop parent name pmd hlookup inode hfresh =>
    simp only [Files.Open.effect]
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Files.Open `LinuxUser.Syscalls.Files.Open.create))))
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Files.Open `LinuxUser.Syscalls.Files.Open.installOpen))))
    have hreg : ((privconst% LinuxUser.Syscalls.Files.Open
        LinuxUser.Syscalls.Files.Open.createdMetadata) rs req pmd inode).kind = .regular := by
      run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
        `LinuxUser.Syscalls.Files.Open `LinuxUser.Syscalls.Files.Open.createdMetadata))))
      rfl
    refine ⟨rfl, (AvoidRel.createRegular P k parent name _ _).trans
        (AvoidRel.installOpenFile _ _ _ _ _ (fun _ => by nofun)),
      Space0Layout.of_sameSpace0 rfl,
      ⟨fun hk => NoKvmDevice.createRegular hk hreg, ReadyKept.same⟩⟩
  | failed err why =>
    simp only [Files.Open.effect]
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Files.Open `LinuxUser.Syscalls.Files.Open.kernelAfterFailure))))
    cases why with
    | createdAfterLookup _ _ _ parent name pmd _ inode _ _ _ =>
      run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
        `LinuxUser.Syscalls.Files.Open `LinuxUser.Syscalls.Files.Open.create))))
      have hreg : ((privconst% LinuxUser.Syscalls.Files.Open
          LinuxUser.Syscalls.Files.Open.createdMetadata) rs req pmd inode).kind = .regular := by
        run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
          `LinuxUser.Syscalls.Files.Open `LinuxUser.Syscalls.Files.Open.createdMetadata))))
        rfl
      exact ⟨rfl, AvoidRel.createRegular P k parent name _ _, Space0Layout.of_sameSpace0 rfl,
        ⟨fun hk => NoKvmDevice.createRegular hk hreg, ReadyKept.same⟩⟩
    | truncation _ _ _ file _ _ _ _ _ st =>
      cases st with
      | unchanged => exact ⟨rfl, AvoidRel.refl P _, Space0Layout.refl _, SideKept.refl _⟩
      | sizeChanged =>
        have hq := Opens.Quiet.truncateContents k file 0
        exact ⟨hq.current, AvoidRel.truncateFileContents P k file 0,
          Space0Layout.truncateFileContents k file 0,
          ⟨fun hk => NoKvmDevice.truncateFileContents hk, (Handled.of_quiet hq).ready⟩⟩
    | _ => exact ⟨rfl, AvoidRel.refl P _, Space0Layout.refl _, SideKept.refl _⟩

theorem openBody_grew {P : Nat → Prop} {raw : RawArguments} {ctx : Context}
    {sp start count rem} (pk : PrefixData ctx.kernel)
    (he : (Files.Open.execute (Files.Open.Arguments.decode raw)).run ctx =
      .error (.input (.grewStack sp start count rem))) :
    ValidGrowthTarget ctx.kernel sp start count := by
  unfold Files.Open.execute Files.Open.Request.execute at he
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at he
  cases hr : Files.Open.Resources.read.run ctx with
  | error e =>
    rw [hr] at he; cases he
    exact (openResources_cur P ctx.kernel.current).grew pk rfl hr
  | ok pair =>
    obtain ⟨rs, c1⟩ := pair
    have hsame1 : c1.kernel = ctx.kernel := (Files.open_resources_of_ok hr).1 ▸ rfl
    rw [hr] at he; dsimp only [bind, Except.bind] at he
    have finish {c : Context} (hc : c.kernel = ctx.kernel)
        (hrest : (Files.Open.Choice.read ctx.kernel rs (Files.Open.Arguments.decode raw).toRequest >>= fun ch =>
          applyEffect (Files.Open.effect ctx.kernel rs (Files.Open.Arguments.decode raw).toRequest ch)).run c =
            .error (.input (.grewStack sp start count rem))) :
        ValidGrowthTarget ctx.kernel sp start count := by
      rcases KWalk.run_bind_error hrest with h3a | ⟨ch, c3, _, h4⟩
      · rw [← hc]; exact (openChoice_cur P c.kernel.current _ _ _).grew (hc ▸ pk) rfl h3a
      · cases h4
    split at he
    · rcases KWalk.run_bind_error he with h2a | ⟨_, c2, r2, h3⟩
      · rw [← hsame1]
        exact (Action.checkUserString P c1.kernel.current _ _).grew (hsame1 ▸ pk) rfl h2a
      · exact finish ((Execs.reads_checkUserString _ _ r2).trans hsame1) h3
    · exact finish hsame1 he

theorem openSyscall {P : Nat → Prop} {k raw answers cpu r} (pk : PrefixData k)
    (noKvm : NoKvmDevice k) (ran : Syscalls.execute k 2 raw answers cpu = .ok r) :
    AvoidRel P k r.kernel ∧ SideKept k r.kernel ∧ Walk.NoRestore r.outcome := by
  refine dispatch_at pk (handler := Handler.returning fun raw =>
      growingStacks (Files.Open.execute (Files.Open.Arguments.decode raw))) rfl (fun {last out} body => ?_) ran
  obtain ⟨v, inner, good⟩ := Walk.returning_run body
  have hboth : AvoidRel P k last.kernel ∧ SideKept k last.kernel := by
    clear good
    let initCtx : Context := { kernel := k, answers := answers, cpu := cpu }
    have pk0 : PrefixData initCtx.kernel := pk
    have noKvm0 : NoKvmDevice initCtx.kernel := noKvm
    change AvoidRel P initCtx.kernel last.kernel ∧ SideKept initCtx.kernel last.kernel
    change (growingStacks (Files.Open.execute (Files.Open.Arguments.decode raw))).run initCtx = .ok (v, last) at inner
    unfold growingStacks at inner
    dsimp only [StateT.run] at inner
    generalize fuelEq : initCtx.answers.length + 1 = fuel at inner
    generalize stateEq : initCtx.kernel = state at inner pk0 noKvm0 ⊢
    generalize answersEq : initCtx.answers = ans at inner
    clear fuelEq stateEq answersEq pk noKvm
    induction fuel generalizing state ans with
    | zero => contradiction
    | succ fuel ih =>
      conv at inner => lhs; whnf
      split at inner
      · rename_i sp start count rem hstep
        dsimp only at inner
        split at inner
        · rename_i stack hmap
          have hgrow : AvoidRel P state (StackGrowth.grow state ⟨sp⟩ start count stack.permissions stack.kind) := by
            by_cases hpeer : (⟨sp⟩ : AddressSpaceId) ≠ ⟨0⟩
            · exact AvoidRel.grow_peer P state hpeer start count stack.permissions stack.kind
            · have hzero : sp = 0 := by
                have : (⟨sp⟩ : AddressSpaceId) = ⟨0⟩ := Classical.not_not.mp hpeer
                exact congrArg AddressSpaceId.val this
              subst hzero
              exact AvoidRel.grow_zero hmap (fun pk' => openBody_grew (P := P) pk' hstep)
          obtain ⟨hih, hside⟩ := ih _ (hgrow.prefixData pk0) (NoKvmDevice.grow noKvm0) _ inner
          exact ⟨hgrow.trans hih, (SideKept.grow state ..).trans hside⟩
        · contradiction
      · rename_i val mid accepted
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj inner)
        obtain ⟨rs, ch, _, hkern, _⟩ := Files.open_run_effect accepted
        rw [hkern]
        have he := openEffect_avoid (P := P) noKvm0 ch
        exact ⟨he.2.1, he.2.2.2⟩
      · contradiction
  exact ⟨hboth.1, hboth.2, good⟩

/-! ### `fork` (57) -/

set_option maxHeartbeats 1600000 in
private theorem fork_side {c u : Context} {v : BitVec 64}
    (ran : Fork.execute.run c = .ok (v, u)) : SideKept c.kernel u.kernel := by
  -- lean-x86: the child's TID is `Clone.Choice.read`'s, and `copy_process` clears the
  -- caller's `PF_NPROC_EXCEEDED` (`forkSettled`); the run is read as `AvoidRel.fork_execute` reads it.
  obtain ⟨parent, entry, proc, space, files, fs, hcaller, hphase, hproc, hspace, htable, hcontext,
    hdriver⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.PrefixDecisions
      ProvableZdr.Gate.Proof.AvoidRel.fork_lookups_any) ran
  obtain ⟨owner, hcur⟩ : ∃ owner, c.kernel.current = some owner := by
    cases h : c.kernel.current with
    | none => simp [KernelData.currentTask?, h] at hcaller
    | some o => exact ⟨o, rfl⟩
  obtain ⟨ck, ans, es, gs, cpu⟩ := c
  simp only at hcaller hproc hspace htable hcontext hdriver hcur ⊢
  let args : Clone.Arguments := ⟨BitVec.ofNat 32 Signal.SIGCHLD,0,0,0,0⟩
  change (Clone.execute args).run _ = _ at ran
  have fork : args.isFork = true := by decide +kernel
  have flag (f : BitVec 32) (member : f ∈ [Clone.CLONE_THREAD,Clone.CLONE_PARENT,Clone.CLONE_SIGHAND,
      Clone.CLONE_PARENT_SETTID,Clone.CLONE_SETTLS,Clone.CLONE_FILES,Clone.CLONE_FS,
      Clone.CLONE_CHILD_SETTID,Clone.CLONE_CHILD_CLEARTID,Clone.CLONE_VM]) : args.has f = false := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with h|h|h|h|h|h|h|h|h|h <;> subst f <;> decide +kernel
  have flags : (args.flags &&& ~~~Clone.modeledFlags != 0) = false := by decide +kernel
  have stack : (args.stack != 0) = false := by decide +kernel
  simp (config := {zeta := false}) (disch := decide) only [Clone.execute, fork, flag, flags, stack,
    Bool.false_and, Bool.true_and, Bool.or_false, Bool.false_or, Bool.not_false,
    Bool.false_eq_true, ↓reduceIte] at ran
  simp [getCurrentTask,getSyscallEntry,getProcess,getAddressSpace,getFileTable,
    getFsContext,getCurrent,setKernel,
    hcaller,hphase,hproc,hspace,htable,hcontext,hcur,hdriver,pure,StateT.pure,Except.pure,
    bind,StateT.bind,Except.bind,StateT.run,get,MonadStateOf.get,set,modify,modifyGet,getThe,
    StateT.get,StateT.set,StateT.modifyGet,MonadStateOf.modifyGet,MonadStateOf.set,
    throw,MonadExceptOf.throw] at ran
  split at ran
  · contradiction
  · rename_i r read
    obtain ⟨choice, ctx⟩ := r
    obtain ⟨same, -⟩ := clone_choice_read read
    obtain ⟨kc, ac, ec, gc, cc⟩ := ctx
    cases (congrArg Context.kernel same : kc = ck)
    cases choice with
    | failed error allowed =>
      simp only [StateT.pure, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ran
      obtain ⟨-, rfl⟩ := ran
      exact .refl _
    | created tid valid unused copied =>
      obtain ⟨n⟩ := tid
      simp [StateT.bind,StateT.get,StateT.pure,StateT.modifyGet,Except.bind,bind,pure,Except.pure,hcur,
        getThe,MonadStateOf.get,get,modify,modifyGet,MonadStateOf.modifyGet,throw,MonadExceptOf.throw,
        StateT.set,set,MonadStateOf.set,Rseq.onFork] at ran
      obtain ⟨-, hu⟩ := ran
      have hgt1 : 1 < n := valid.1
      have hnePid1 : (⟨n⟩ : Tid) ≠ pid1 := fun eq => by
        have := congrArg Tid.val eq; change n = 1 at this; omega
      have hnCmp : compare (⟨n⟩ : Tid) pid1 ≠ .eq := fun eq => hnePid1 ((tid_compare_eq _ _).mp eq)
      have hownerProc : ck.process? parent.process = some proc := by
        simpa [KernelData.currentProcess?, hcaller] using hproc
      refine ⟨NoKvmDevice.of_sameMetadata (by rw [← hu]; rfl), fun ready => ⟨?_, ?_, ?_⟩⟩
      · rw [← hu]; exact ready.root
      · have hinit := ready.init
        simp only [KernelData.task?, Std.TreeMap.get?_eq_getElem?] at hinit
        rw [← hu]
        change (((ck.tasks.modify owner forkSettled).insert ⟨n⟩ _)[pid1]?).map Task.process = _
        rw [Std.TreeMap.getElem?_insert, if_neg hnCmp, Std.TreeMap.getElem?_modify]
        split
        · rename_i same
          cases Std.LawfulEqCmp.eq_of_compare same
          simpa only [Option.map_map, Function.comp_def, forkSettled] using hinit
        · exact hinit
      · intro pid p hp sig
        rw [← hu] at hp
        simp only [Id.run, KernelData.process?, KernelData.setTask, KernelData.modifyTask,
          Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert] at hp
        split at hp
        · cases Option.some.inj hp
          exact ready.actions parent.process proc hownerProc sig
        · exact ready.actions pid p (by simpa [KernelData.process?, Std.TreeMap.get?_eq_getElem?] using hp) sig

theorem fork {P : Nat → Prop} {k raw answers cpu r} (pk : PrefixData k)
    (hno : (∀ a, P a) → k.current ≠ some pid1)
    (ran : Syscalls.execute k 57 raw answers cpu = .ok r) :
    AvoidRel P k r.kernel ∧ SideKept k r.kernel ∧ Walk.NoRestore r.outcome :=
  dispatch_at pk (handler := Handler.returning fun _ => Fork.execute) rfl
    (fun body => by
      obtain ⟨v, inner, good⟩ := Walk.returning_run body
      exact ⟨(AvoidRel.fork_execute hno inner).1, fork_side inner, good⟩) ran

end PrefixSyscalls

end ProvableZdr.Gate.Proof
