import ProvableZdr.Gate.TraceProofs.ChildReplyHandlers

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.VM
open scoped LinuxUserProofs.VM.FileTableOrder

/-- These are the open-file fields compared by OpenAgree. Closing another regular file
may remove an epoll interest, which preserves both fields. -/
private def attributes (f : OpenFile) := (f.offset, f.status)

private theorem attributesAfterErase (files : OpenFileTable) {closing keep : OpenFileId}
    (other : closing ≠ keep) :
    ((files.erase closing).openFiles.get? keep).map attributes =
      (files.openFiles.get? keep).map attributes := by
  simp only [OpenFileTable.erase,OpenFileTable.mapEpolls,Std.TreeMap.get?_eq_getElem?,
    Std.TreeMap.getElem?_map,Std.TreeMap.getElem?_erase]
  have diff : compare closing keep ≠ .eq := fun h => other (Std.compare_eq_iff_eq.mp h)
  simp only [diff,ite_false,Option.map_map]
  cases found : files.openFiles[keep]? with
  | none => simp
  | some f => cases kind : f.target.testEpoll <;> simp [kind,attributes]

private theorem closeAttributes {k : KernelData} {t fd closing f inode keep}
    (clean : NoKvm k) (fileAt : k.openFiles.openFiles.get? closing = some f)
    (file : f.target = .file inode) (other : closing ≠ keep) :
    ((closeKernel k t fd closing).openFiles.openFiles.get? keep).map attributes =
      (k.openFiles.openFiles.get? keep).map attributes := by
  let closed := k.modifyFileTable t.fileTable (·.erase fd)
  have noKvm : NoKvm closed := ⟨clean.files,clean.vms⟩
  change ((if closed.openFileHeld closing then closed else releasedFileResources closed closing).openFiles.openFiles.get? keep).map _ = _
  split
  · rfl
  · have present : closed.openFiles.openFiles.get? closing = some f := fileAt
    simp only [releasedFileResources,releaseDriver_noKvm noKvm closing,present,file,OpenTarget.testPipe]
    exact attributesAfterErase k.openFiles other

private def fdAttributes (k : KernelData) (tid : Tid) (fd : Nat) := do
  let t ← k.task? tid
  let tab ← k.fileTable? t.fileTable
  let ent ← tab.descriptors.get? fd
  let f ← k.openFiles.openFiles.get? ent.openFileId
  pure (attributes f)

private theorem closeFdAttributes {k : KernelData} {tid t raw sink}
    (site : CloseFileSite k raw sink) (clean : NoKvm k) (taskAt : k.task? tid = some t)
    (tableAt : k.fileTable? t.fileTable = some site.table) (aliases : EngineFdAliases site.table)
    (high : 2 < (raw.arg1.setWidth 32).toNat) (n : Nat) :
    let fd := (raw.arg1.setWidth 32).toNat
    fdAttributes (closeKernel k t fd site.entry.openFileId) tid n =
      if n = fd then none else fdAttributes k tid n := by
  let fd := (raw.arg1.setWidth 32).toNat
  let out := closeKernel k t fd site.entry.openFileId
  have taskOut : out.task? tid = some t :=
    (congrArg (fun ts => ts.get? tid) (closeKernel_releaseKept clean t fd site.entry.openFileId).tasks).trans taskAt
  have tableOut : out.fileTable? t.fileTable = some (site.table.erase fd) := by
    obtain ⟨_,_,eq⟩ := closeKernel_shape clean t fd site.entry.openFileId
    dsimp only [out]
    rw [eq]
    change (k.fileTables.modify t.fileTable (·.erase fd)).get? t.fileTable = _
    have lookup : k.fileTables.get? t.fileTable = some site.table := tableAt
    simpa only [Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_modify_self,lookup,Option.map_some] using
      congrArg (Option.map (·.erase fd)) lookup
  change fdAttributes out tid n = if n = fd then none else fdAttributes k tid n
  simp only [fdAttributes,taskOut,taskAt,tableAt,tableOut,Option.bind_eq_bind,Option.bind_some,
    FileTable.erase,Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_erase]
  by_cases same : n = fd
  · subst n; simp
  · simp only [Nat.compare_eq_eq,same,Ne.symm same,ite_false]
    cases slot : site.table.descriptors[n]? with
    | none => rfl
    | some e =>
      have distinct : site.entry.openFileId ≠ e.openFileId := by
        intro eq
        rcases aliases site.descriptor slot eq with ne | ⟨one,_⟩ | ⟨two,_⟩ <;> omega
      simpa only [Option.map_eq_bind,Option.bind_some,Option.pure_def,Std.TreeMap.get?_eq_getElem?,out,Function.comp_def] using (closeAttributes (t := t) (fd := fd) clean site.openFile site.target distinct)

/-- On matching regular-file closes of fd 3 or 4, both machines remove the same descriptor.
All surviving descriptors retain the offsets and status flags previously paired by OpenAgree. -/
theorem closeOpenAgree {run j s jt st e} (site : ChildSyscallSite run j s jt st e)
    (high : 2 < ((Engine.syscallArguments e.context).arg1.setWidth 32).toNat)
    (jl : CloseFileSite j.external (Engine.syscallArguments e.context) run.sink)
    (sl : CloseFileSite s.external (Engine.syscallArguments e.context) soloPorts.sink) :
    let fd := ((Engine.syscallArguments e.context).arg1.setWidth 32).toNat
    OpenAgree run.tid (closeKernel j.external jt fd jl.entry.openFileId)
      (closeKernel s.external st fd sl.entry.openFileId) := by
  have tableAt {k : KernelState} {t raw sink} (p : StartupCall.Pending k run.tid t e)
      (f : CloseFileSite k.external raw sink) : k.external.fileTable? t.fileTable = some f.table := by
    simpa [KernelData.currentFileTable?,KernelData.currentTask?,p.current,p.found] using f.files
  have aliasAt {k : KernelState} {t raw sink} (p : StartupCall.Pending k run.tid t e)
      (f : CloseFileSite k.external raw sink) (rows : ChildFdRows run.tid k.external) : EngineFdAliases f.table := by
    obtain ⟨t',tab,found,slot,aliases⟩ := rows
    cases Option.some.inj (p.found.symm.trans found)
    cases Option.some.inj (slot.symm.trans (tableAt p f))
    exact aliases
  have old {n ab} (hit : fdAttributes s.external run.tid n = some ab) :
      fdAttributes j.external run.tid n = some ab := by
    simp only [fdAttributes,site.solo.found,tableAt site.solo sl,Option.bind_eq_bind,Option.bind_some,
      Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at hit
    obtain ⟨se,atSlot,sf,atFile,rfl⟩ := hit
    obtain ⟨je,jf,slot,file,off,status⟩ := site.files.fromSolo site.joint.found site.solo.found
      (tableAt site.joint jl) (tableAt site.solo sl) atSlot atFile
    change jl.table.descriptors.get? n = some je at slot
    simp only [fdAttributes,site.joint.found,tableAt site.joint jl,Option.bind_eq_bind,Option.bind_some,
      slot,file,Option.pure_def,attributes,off,status]
  constructor
  intro a b ta tb n se sf ja sb tabA tabB ss fs
  have hit : fdAttributes (closeKernel s.external st ((Engine.syscallArguments e.context).arg1.setWidth 32).toNat sl.entry.openFileId) run.tid n = some (attributes sf) := by
    change tb.descriptors.get? n = some se at ss
    simp only [fdAttributes,sb,tabB,ss,fs,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
  rw [closeFdAttributes sl site.solo.kvm site.solo.found (tableAt site.solo sl) (aliasAt site.solo sl site.related.ext.extra.soloFds) high] at hit
  split at hit
  · contradiction
  next other =>
    have jhit := old hit
    rw [← ite_eq_right other (t := none) (e := fdAttributes j.external run.tid n),
      ← closeFdAttributes jl site.joint.kvm site.joint.found (tableAt site.joint jl) (aliasAt site.joint jl site.related.ext.extra.jointFds) high] at jhit
    simp only [fdAttributes,ja,tabA,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at jhit
    obtain ⟨je,slot,jf,file,eq⟩ := jhit
    exact ⟨je,jf,slot,file,congrArg Prod.fst eq,congrArg Prod.snd eq⟩

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
