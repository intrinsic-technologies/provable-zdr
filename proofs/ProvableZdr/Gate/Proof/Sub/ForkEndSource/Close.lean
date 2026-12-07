import ProvableZdr.Gate.Proof.Sub.ForkEndSource.CloseSuffix
import ProvableZdr.Gate.Proof.Machine.Extra.RetainedPipe
import ProvableZdr.Gate.Contracts.Cleanup.Close

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup
open Spec Spec.Gate CallSetup Contracts.Reply LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Files

/-- Closing another slot retains the pipe even when the slots share an open-file ID. -/
private theorem other_slot {k : KernelData} {task : Task} {table : FileTable}
    (safe : VM.NoKvm k) (tab : k.fileTable? task.fileTable = some table)
    {fd n : Nat} (ne : n ≠ fd) (closing : OpenFileId) {entry : DescriptorEntry} {f pipe}
    (slot : table.descriptors.get? n = some entry)
    (old : k.openFiles.openFiles.get? entry.openFileId = some f) (kind : f.target = .pipe pipe) :
    ∃ tbl, (VM.closeKernel k task fd closing).fileTable? task.fileTable = some tbl ∧
      tbl.descriptors.get? n = some entry ∧
      (VM.closeKernel k task fd closing).openFiles.openFiles.get? entry.openFileId = some f := by
  let mid := k.modifyFileTable task.fileTable (·.erase fd)
  have midTab : mid.fileTable? task.fileTable = some (table.erase fd) := by
    simp only [mid,fileTable?_modifyFileTable,ite_true,tab,Option.map_some]
  have cmp : compare fd n ≠ .eq := fun h => ne (Std.LawfulEqCmp.eq_of_compare h).symm
  have retained : (table.erase fd).descriptors.get? n = some entry := by
    simpa only [FileTable.erase,Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_erase,cmp,↓reduceIte] using slot
  refine ⟨_,(privconst% ProvableZdr.Gate.Contracts.Cleanup.Close ProvableZdr.Gate.Proof.Cleanup.closed_table)
    safe tab fd closing,retained,?_⟩
  change (if mid.openFileHeld closing then mid else VM.releasedFileResources mid closing).openFiles.openFiles.get? _ = _
  split
  · exact old
  · rename_i unused
    have still := TwoProcessFrame.held_of_descriptor mid midTab retained
    have apart : closing ≠ entry.openFileId := fun eq => unused (eq ▸ still)
    have clean : VM.NoKvm mid := ⟨safe.files,safe.vms⟩
    exact (privconst% ProvableZdr.Gate.Proof.Machine.Extra.RetainedPipe
      ProvableZdr.Gate.Proof.Extra.ChildTrack.releaseResources_pipe) clean apart old kind

theorem inputClose_files {h s w u es answers input fd} (inv : Invariant installed h s w)
    (mi : MachineInv s) (pend : Launch.PendingPipeClose input fd s)
    (step : Engine.step P s (.reply answers) = .next u es) {n f id} (ne : n ≠ fd)
    (old : descriptorFile? s pid1 n = some f) (kind : f.target = .pipe id) :
    descriptorFile? u pid1 n = some f := by
  obtain ⟨c,pending,nr,arg,_⟩ := pend.call
  obtain ⟨opened,found,pipe,_⟩ := pend.wrExist
  have task : s.external.task? pid1 = some c.task := Option.get_mem c.present
  have cur : s.external.currentTask? = some c.task := by simp [KernelData.currentTask?,c.selected,task]
  simp only [descriptorFile?,task,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff] at found
  obtain ⟨table,tab,entry,slot,file⟩ := found
  have fdEq : ((Engine.syscallArguments c.entry.context).arg1.setWidth 32).toNat = fd := by
    rw [arg]; have := pend.fd0Lt; simp [BitVec.toNat_ofNat]; omega
  have slot' : table.descriptors.get? ((Engine.syscallArguments c.entry.context).arg1.setWidth 32).toNat =
      some entry := fdEq ▸ slot
  have files : s.external.currentFileTable? = some table := by
    simp [KernelData.currentFileTable?,cur,tab]
  obtain ⟨r,dispatch,_⟩ := launch_reply_dispatch inv pending step
  have which : catalog.lookup 3 =
      some (Handler.returning fun raw => Close.execute (Close.Arguments.decode raw)) := rfl
  obtain ⟨v,last,_,_,body,_⟩ := Files.dispatch_return which (nr ▸ dispatch)
  have safe := (privconst% ProvableZdr.Gate.Proof.Pid1Prov.ForkPipeClose ProvableZdr.Gate.Proof.Pid1Prov.releaseReady)
    (ctx := ⟨s.external,answers,[],none,Engine.cpuInfo P⟩) cur files slot' file pipe body
  have ready : VM.CloseReady s.external (Engine.syscallArguments c.entry.context) := by
    refine ⟨⟨c.task,table,cur,files,?_⟩,inv.endpoint.noKvm⟩
    dsimp only
    intro other atFd
    obtain rfl := Option.some.inj (slot'.symm.trans atFd)
    exact ⟨by rw [file]; rfl,safe⟩
  obtain ⟨v,k,closed,tasks,_,_,done_⟩ := launch_close_reply inv pending nr ready step
  have current : k.current = some pid1 := by
    cases closed with
    | badf _ _ => exact c.selected
    | closed _ _ _ _ _ =>
      exact (VM.closeKernel_releaseKept inv.endpoint.noKvm _ _ _).current.trans c.selected
  obtain ⟨returned,_⟩ := (privconst% ProvableZdr.Gate.Contracts.Launch.DeadlinesPrepSyscall
    ProvableZdr.Gate.Proof.Launch.completeSyscall_return_prep) inv mi current
    (by simpa only [KernelData.task?,tasks] using task) done_
  rw [returned]
  simp only [descriptorFile?,task,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff] at old
  obtain ⟨tbl,atTbl,desc,atSlot,atFile⟩ := old
  change descriptorFile? {s with external := k.setTask pid1 {c.task with phase := .user}} pid1 n = _
  simp only [descriptorFile?,task?_setTask,ite_true,Option.bind_some,Option.bind_eq_bind,Option.bind_eq_some_iff]
  cases closed with
  | badf _ _ => exact ⟨tbl,atTbl,desc,atSlot,atFile⟩
  | closed taskAt tableAt lookup _ _ =>
    obtain rfl := Option.some.inj (cur.symm.trans taskAt)
    obtain rfl := Option.some.inj (files.symm.trans tableAt)
    obtain rfl := Option.some.inj (slot'.symm.trans lookup)
    obtain ⟨other,atOther,stays,live⟩ := other_slot inv.endpoint.noKvm atTbl ne entry.openFileId atSlot atFile kind
    exact ⟨other,fdEq ▸ atOther,desc,stays,fdEq ▸ live⟩

end ProvableZdr.Gate.Proof.Sub.ChildSetup
