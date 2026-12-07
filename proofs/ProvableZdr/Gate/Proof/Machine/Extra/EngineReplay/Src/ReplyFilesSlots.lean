import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ReplyFilesRead
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.CloseAgree
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.OpenSlotSteps
import LinuxUserProofs.VM.OpenFresh

/-! # The descriptor relation across `close` and `open`

Both calls change the engine's descriptor table, so they do not keep `FileRows`. A returning
reply (`ReturningReply`) completes to `replyAfter`, whose rows are the handler's kernel's rows
(`returningRows`). On that kernel:

* `close` of a regular file at descriptor 3 or 4 (`CloseFileSite`) erases the slot; every other
  descriptor names the same object (`closeTargets`), and a pipe another description opens stays
  (`closeKernel_keeps_open`);
* a successful `open` installs one description at the same slot on both machines
  (`installTargets`). -/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.VM
open LinuxUser.Syscalls LinuxUserProofs.EngineProjection
open scoped LinuxUserProofs.VM.FileTableOrder

set_option autoImplicit false

/-! ## Returning replies -/

/-- `replyAfter` is the handler's kernel with the caller back in user mode: the same rows. -/
theorem replyAfterRows {k : KernelState} {tid : Tid} {jk : KernelData} {t' : Task} (source : PipeId)
    (saved : SyscallEntry) (value : BitVec 64) (found : jk.task? tid = some t') :
    FileRows tid source {k with external := jk} (replyAfter k tid jk t' saved value) := by
  refine FileRows.ofTables ?_ rfl rfl rfl
  change ((jk.setTask tid {t' with phase := .user}).task? tid).map Task.fileTable = (jk.task? tid).map Task.fileTable
  rw [task?_setTask,found]
  simp

/-- The engine's reply to a returning handler run completes to `replyAfter`. -/
theorem returningRows {k u : KernelState} {tid t e answers events} {jk : KernelData} {t' : Task}
    {saved : SyscallEntry} {value : BitVec 64} {evs : List Event}
    (source : PipeId) (entry : PendingEntry k tid t e) (ret : ReturningReply k tid e answers jk t' saved value evs)
    (step : Engine.step P k (.reply answers) = .next u events) :
    FileRows tid source {k with external := jk} u := by
  have normal := accepted_return_normal entry ret.executed step
  have mine := engine_reply_returns _ _ _ _ _ _ _ _ _ entry.current entry.found entry.phase entry.filters
    ret.executed rfl normal ret.current ret.found ret.pending ret.quiet ret.refresh ret.areas
  obtain ⟨rfl,_⟩ := Step.Result.next.inj (step.symm.trans mine)
  exact replyAfterRows source saved value ret.found

/-- A handler that returns without changing the kernel. -/
theorem unchangedReturning {k : KernelState} {tid t e answers value}
    (pending : StartupCall.Pending k tid t e)
    (ran : Syscalls.execute k.external (e.context.get .rax &&& 0xffffffff) (Engine.syscallArguments e.context)
      answers profileCpu = .ok ⟨.returns value,k.external,[]⟩) :
    ReturningReply k tid e answers k.external t e value [] :=
  ⟨ran,pending.current,pending.found,pending.phase,pending.quiet,pending.refresh,areasKept_of_memory rfl rfl⟩

/-- The relation from the two handler kernels to the two replies. -/
theorem FilePair.returning {run : ChildRun} {j s finish next : KernelState} {jt st e answers events}
    {jk sk : KernelData} {jt' st' : Task} {js ss : SyscallEntry} {jv sv : BitVec 64} {jes ses : List Event}
    (je : PendingEntry j run.tid jt e) (se : PendingEntry s run.tid st e)
    (jr : ReturningReply j run.tid e answers jk jt' js jv jes)
    (sr : ReturningReply s run.tid e answers sk st' ss sv ses)
    (pair : FilePair run {j with external := jk} {s with external := sk})
    (actual : Engine.step P j (.reply answers) = .next finish events)
    (solo : Engine.step P s (.reply answers) = .next next events) : FilePair run finish next :=
  FilePair.solo (FilePair.joint pair (returningRows run.source je jr actual)) (returningRows soloPorts.source se sr solo)

/-! ## A description on a pipe -/

/-- The descriptor-table walk to `fd`. -/
theorem descriptorFile_split (x : KernelState) (tid : Tid) (n : Nat) : descriptorFile? x tid n =
    (((x.external.task? tid).bind fun t => x.external.fileTable? t.fileTable).bind
      fun table => table.descriptors.get? n).bind
      fun entry => x.external.openFiles.openFiles.get? entry.openFileId := by
  simp only [descriptorFile?,Option.bind_eq_bind,Option.bind_assoc]

theorem descriptorFile_at {k : KernelState} {tid t} {table : FileTable} {n : Nat}
    (found : k.external.task? tid = some t) (tab : k.external.fileTable? t.fileTable = some table) :
    descriptorFile? k tid n = (table.descriptors.get? n).bind fun e => k.external.openFiles.openFiles.get? e.openFileId := by
  rw [descriptorFile_split,found,Option.bind_some,tab,Option.bind_some]

/-! ## `close` of a regular file -/

private theorem keyAfterErase (files : OpenFileTable) {closing keep : OpenFileId} (other : closing ≠ keep) :
    ((files.erase closing).openFiles.get? keep).map FileFrame.key =
      (files.openFiles.get? keep).map FileFrame.key := by
  simp only [OpenFileTable.erase,OpenFileTable.mapEpolls,Std.TreeMap.get?_eq_getElem?,
    Std.TreeMap.getElem?_map,Std.TreeMap.getElem?_erase]
  have diff : compare closing keep ≠ .eq := fun h => other (Std.compare_eq_iff_eq.mp h)
  simp only [diff,ite_false,Option.map_map]
  cases found : files.openFiles[keep]? with
  | none => simp
  | some f => cases target : f.target <;> simp [target,FileFrame.key,OpenTarget.testEpoll]

private theorem closeKeys {k : KernelData} {t : Task} {fd : Nat} {closing : OpenFileId} {f : OpenFile}
    {inode : FileId} {keep : OpenFileId}
    (clean : NoKvm k) (fileAt : k.openFiles.openFiles.get? closing = some f)
    (file : f.target = .file inode) (other : closing ≠ keep) :
    ((closeKernel k t fd closing).openFiles.openFiles.get? keep).map FileFrame.key =
      (k.openFiles.openFiles.get? keep).map FileFrame.key := by
  let closed := k.modifyFileTable t.fileTable (·.erase fd)
  have noKvm : NoKvm closed := ⟨clean.files,clean.vms⟩
  change ((if closed.openFileHeld closing then closed else releasedFileResources closed closing).openFiles.openFiles.get? keep).map _ = _
  split
  · rfl
  · have present : closed.openFiles.openFiles.get? closing = some f := fileAt
    simp only [releasedFileResources,releaseDriver_noKvm noKvm closing,present,file,OpenTarget.testPipe]
    exact keyAfterErase k.openFiles other

theorem closeTask {k : KernelData} {tid : Tid} {t : Task} (clean : NoKvm k) (taskAt : k.task? tid = some t)
    (fd : Nat) (id : OpenFileId) : (closeKernel k t fd id).task? tid = some t :=
  (congrArg (fun ts => ts.get? tid) (closeKernel_releaseKept clean t fd id).tasks).trans taskAt

theorem closeTable {k : KernelData} {t : Task} {table : FileTable} (clean : NoKvm k)
    (tableAt : k.fileTable? t.fileTable = some table) (fd : Nat) (id : OpenFileId) :
    (closeKernel k t fd id).fileTable? t.fileTable = some (table.erase fd) := by
  obtain ⟨_,_,eq⟩ := closeKernel_shape clean t fd id
  rw [eq]
  change (k.fileTables.modify t.fileTable (·.erase fd)).get? t.fileTable = _
  have lookup : k.fileTables.get? t.fileTable = some table := tableAt
  simpa only [Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_modify_self,lookup,Option.map_some] using
    congrArg (Option.map (·.erase fd)) lookup

/-- After closing the regular file at `fd > 2`, descriptor `fd` is gone and every other descriptor
names the same object. -/
theorem closeTargets {k : KernelState} {tid t raw sink} (site : CloseFileSite k.external raw sink)
    (clean : NoKvm k.external) (taskAt : k.external.task? tid = some t)
    (tableAt : k.external.fileTable? t.fileTable = some site.table) (aliases : EngineFdAliases site.table)
    (high : 2 < (raw.arg1.setWidth 32).toNat)
    (plain : ∀ n f, descriptorFile? k tid n = some f → (∃ p, f.target = .pipe p) ∨ ∃ i, f.target = .file i)
    (n : Nat) :
    (descriptorFile? {k with external := closeKernel k.external t (raw.arg1.setWidth 32).toNat site.entry.openFileId}
      tid n).map OpenFile.target =
      if n = (raw.arg1.setWidth 32).toNat then none else (descriptorFile? k tid n).map OpenFile.target := by
  let fd := (raw.arg1.setWidth 32).toNat
  have taskOut := closeTask clean taskAt fd site.entry.openFileId
  have tableOut := closeTable clean tableAt fd site.entry.openFileId
  rw [descriptorFile_at (k := {k with external := closeKernel k.external t fd site.entry.openFileId}) taskOut tableOut,
    descriptorFile_at taskAt tableAt]
  have seen := plain n
  rw [descriptorFile_at taskAt tableAt] at seen
  simp only [FileTable.erase,Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_erase] at seen ⊢
  by_cases same : n = fd
  · simp [same,fd]
  · have ne : compare fd n ≠ .eq := fun h => same (Std.compare_eq_iff_eq.mp h).symm
    simp only [ne,ite_false]
    rw [ite_eq_right same]
    cases slot : site.table.descriptors[n]? with
    | none => rfl
    | some e =>
      have distinct : site.entry.openFileId ≠ e.openFileId := by
        intro eq
        rcases aliases site.descriptor slot eq with h | ⟨one,_⟩ | ⟨two,_⟩ <;> omega
      have keys := closeKeys (t := t) (fd := fd) clean site.openFile site.target distinct
      rw [slot] at seen
      simp only [Option.bind_some] at seen ⊢
      simp only [Std.TreeMap.get?_eq_getElem?] at keys
      cases before : k.external.openFiles.openFiles[e.openFileId]? with
      | none =>
        rw [before,Option.map_none] at keys
        rw [Option.map_eq_none_iff.mp keys]
      | some g =>
        rw [before,Option.map_some,FileFrame.key_plain (seen g before)] at keys
        obtain ⟨g',after,eq⟩ := Option.map_eq_some_iff.mp keys
        rw [after,Option.map_some,Option.map_some,FileFrame.key_some eq]

/-- Closing a regular file keeps a pipe that another description opens. -/
theorem closeKeepsPipe {k : KernelData} {t : Task} {fd : Nat} {closing keep : OpenFileId} {f g : OpenFile}
    {inode : FileId} {pipe : PipeId} (clean : NoKvm k) (fileAt : k.openFiles.openFiles.get? closing = some f)
    (file : f.target = .file inode) (keepAt : k.openFiles.openFiles.get? keep = some g) (onPipe : g.target = .pipe pipe) :
    (closeKernel k t fd closing).pipe? pipe = k.pipe? pipe := by
  have other : closing ≠ keep := by
    rintro rfl
    rw [fileAt] at keepAt
    cases keepAt
    rw [file] at onPipe
    cases onPipe
  exact (closeKernel_keeps_open clean t fd other keepAt (by rw [onPipe]; intro _ h; cases h)).2 pipe onPipe

/-- The relation across a regular-file `close` of the same descriptor above 2 on both machines,
when descriptor 0 of each names its input pipe. -/
theorem FilePair.close {run : ChildRun} {j s : KernelState} {jt st raw}
    (pair : FilePair run j s) (jl : CloseFileSite j.external raw run.sink)
    (sl : CloseFileSite s.external raw soloPorts.sink)
    (jclean : NoKvm j.external) (sclean : NoKvm s.external)
    (jtask : j.external.task? run.tid = some jt) (stask : s.external.task? run.tid = some st)
    (jtab : j.external.fileTable? jt.fileTable = some jl.table) (stab : s.external.fileTable? st.fileTable = some sl.table)
    (jaliases : EngineFdAliases jl.table) (saliases : EngineFdAliases sl.table)
    (high : 2 < (raw.arg1.setWidth 32).toNat)
    (jplain : ∀ n f, descriptorFile? j run.tid n = some f → (∃ p, f.target = .pipe p) ∨ ∃ i, f.target = .file i)
    (splain : ∀ n f, descriptorFile? s run.tid n = some f → (∃ p, f.target = .pipe p) ∨ ∃ i, f.target = .file i)
    (jin : ∃ f, descriptorFile? j run.tid 0 = some f ∧ f.target = .pipe run.source)
    (sin : ∃ f, descriptorFile? s run.tid 0 = some f ∧ f.target = .pipe soloPorts.source) :
    FilePair run {j with external := closeKernel j.external jt (raw.arg1.setWidth 32).toNat jl.entry.openFileId}
      {s with external := closeKernel s.external st (raw.arg1.setWidth 32).toNat sl.entry.openFileId} := by
  let fd := (raw.arg1.setWidth 32).toNat
  refine ⟨fun n mem => ?_,?_,?_⟩
  · rw [closeTargets jl jclean jtask jtab jaliases high jplain n]
    have right := closeTargets sl sclean stask stab saliases high splain n
    rw [show (descriptorFile? {s with external := closeKernel s.external st fd sl.entry.openFileId} run.tid n).map
        (fun file => jointTarget run file.target) =
      ((descriptorFile? {s with external := closeKernel s.external st fd sl.entry.openFileId} run.tid n).map
        OpenFile.target).map (jointTarget run) by rw [Option.map_map]; rfl, right]
    by_cases same : n = fd
    · simp only [fd] at same; simp [same]
    · simp only [fd] at same
      rw [ite_eq_right same,ite_eq_right same,Option.map_map]
      exact pair.targets n mem
  · intro ut vt a b atU atV tabU tabV
    have ju := closeTask jclean jtask fd jl.entry.openFileId
    have sv := closeTask sclean stask fd sl.entry.openFileId
    cases Option.some.inj (atU.symm.trans ju)
    cases Option.some.inj (atV.symm.trans sv)
    cases Option.some.inj (tabU.symm.trans (closeTable jclean jtab fd jl.entry.openFileId))
    cases Option.some.inj (tabV.symm.trans (closeTable sclean stab fd sl.entry.openFileId))
    exact OpenSlotBits.close (pair.slots jtask stask jtab stab) fd
  · obtain ⟨p,q,jp,sq,layout,one⟩ := pair.stdin
    obtain ⟨jf,jat,jpipe⟩ := jin
    obtain ⟨sf,sat,spipe⟩ := sin
    rw [descriptorFile_at jtask jtab] at jat
    rw [descriptorFile_at stask stab] at sat
    obtain ⟨je,_,jfile⟩ := Option.bind_eq_some_iff.mp jat
    obtain ⟨se,_,sfile⟩ := Option.bind_eq_some_iff.mp sat
    refine ⟨p,q,?_,?_,layout,one⟩
    · exact (closeKeepsPipe jclean jl.openFile jl.target jfile jpipe).trans jp
    · exact (closeKeepsPipe sclean sl.openFile sl.target sfile spipe).trans sq

/-! ## `open` -/

private theorem installTask {k : KernelData} {tid : Tid} {t : Task} (found : k.task? tid = some t)
    (table : FileTableId) (fd : Nat) (f : OpenFile) : (k.installOpenFile table fd f false).task? tid = some t :=
  found

private theorem installTable {k : KernelData} {t : Task} {table : FileTable}
    (atTable : k.fileTable? t.fileTable = some table) (fd : Nat) (f : OpenFile) :
    (k.installOpenFile t.fileTable fd f false).fileTable? t.fileTable =
      some (table.insert fd ⟨k.freshOpenFile,false⟩) := by
  change (k.fileTables.modify t.fileTable (·.insert fd ⟨k.freshOpenFile,false⟩))[t.fileTable]? = _
  rw [Std.TreeMap.getElem?_modify_self]
  change k.fileTables[t.fileTable]? = some table at atTable
  rw [atTable]; rfl

/-- `OpenHandler.descriptorFile_installed` (private there). -/
private theorem descriptorInstalled {k : KernelState} {tid : Tid} {t : Task} {table : FileTable}
    (found : k.external.task? tid = some t) (atTable : k.external.fileTable? t.fileTable = some table)
    (fd : Nat) (f : OpenFile) (n : Nat) :
    descriptorFile? {k with external := k.external.installOpenFile t.fileTable fd f false} tid n =
      if n = fd then some f else descriptorFile? k tid n := by
  have task : (k.external.installOpenFile t.fileTable fd f false).task? tid = some t := found
  have table' := installTable atTable fd f
  simp only [descriptorFile?, Option.bind_eq_bind, task, table', found, atTable, Option.bind_some]
  by_cases same : n = fd
  · subst same
    rw [ite_eq_left rfl]
    have entry : (table.insert n ⟨k.external.freshOpenFile,false⟩).descriptors.get? n =
        some ⟨k.external.freshOpenFile,false⟩ := by
      simp [FileTable.insert]
    rw [entry, Option.bind_some]
    change (k.external.openFiles.openFiles.insert k.external.freshOpenFile f).get? k.external.freshOpenFile = some f
    simp
  · rw [ite_eq_right same]
    have entry : (table.insert fd ⟨k.external.freshOpenFile,false⟩).descriptors.get? n = table.descriptors.get? n := by
      simp [FileTable.insert, Std.TreeMap.getElem?_insert, Ne.symm same]
    rw [entry]
    cases old : table.descriptors.get? n with
    | none => rfl
    | some x =>
      have ne : x.openFileId ≠ k.external.freshOpenFile := descriptor_ne_freshOpenFile atTable old
      simp only [Option.bind_some]
      change (k.external.openFiles.openFiles.insert k.external.freshOpenFile f).get? x.openFileId = _
      simp [Std.TreeMap.getElem?_insert, Ne.symm ne]

/-- The relation across one installed description at the same slot on both machines, with the
same object. -/
theorem FilePair.install {run : ChildRun} {j s : KernelState} {jt st : Task} {a b : FileTable} {fd : Nat}
    {f g : OpenFile} (pair : FilePair run j s)
    (jtask : j.external.task? run.tid = some jt) (stask : s.external.task? run.tid = some st)
    (jtab : j.external.fileTable? jt.fileTable = some a) (stab : s.external.fileTable? st.fileTable = some b)
    (target : f.target = jointTarget run g.target) :
    FilePair run {j with external := j.external.installOpenFile jt.fileTable fd f false}
      {s with external := s.external.installOpenFile st.fileTable fd g false} := by
  refine ⟨fun n mem => ?_,?_,?_⟩
  · rw [descriptorInstalled jtask jtab fd f n,descriptorInstalled stask stab fd g n]
    by_cases same : n = fd
    · rw [ite_eq_left same,ite_eq_left same]
      simp [target]
    · rw [ite_eq_right same,ite_eq_right same]
      exact pair.targets n mem
  · intro ut vt x y atU atV tabU tabV
    cases Option.some.inj (atU.symm.trans (installTask jtask jt.fileTable fd f))
    cases Option.some.inj (atV.symm.trans (installTask stask st.fileTable fd g))
    cases Option.some.inj (tabU.symm.trans (installTable jtab fd f))
    cases Option.some.inj (tabV.symm.trans (installTable stab fd g))
    exact OpenSlotBits.install (pair.slots jtask stask jtab stab) fd _ _
  · obtain ⟨p,q,jp,sq,layout,one⟩ := pair.stdin
    exact ⟨p,q,jp,sq,layout,one⟩

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
