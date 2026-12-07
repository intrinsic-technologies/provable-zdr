import ProvableZdr.Gate.Proof.Sub.ChildSetup.ForkQueues
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.ReleasePipes
import ProvableZdr.Gate.Contracts.Launch.ExecPipes

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup
open Spec Spec.Gate CallSetup Contracts.Reply LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Files

private theorem retained {k : KernelData} (free : VM.NoKvm k) (task : Task) (fd : Nat)
    (file reader : OpenFileId) (rd : OpenFile) (id : PipeId)
    (found : (VM.closeKernel k task fd file).openFiles.openFiles.get? reader = some rd)
    (target : rd.target = .pipe id) : (VM.closeKernel k task fd file).pipe? id = k.pipe? id := by
  let closed := k.modifyFileTable task.fileTable (·.erase fd)
  have safe : VM.NoKvm closed := ⟨free.files,free.vms⟩
  by_cases held : closed.openFileHeld file = true
  · have eq : VM.closeKernel k task fd file = closed := ite_eq_left held
    rw [eq]; rfl
  · have eq : VM.closeKernel k task fd file = VM.releasedFileResources closed file := ite_eq_right held
    rw [eq] at found ⊢
    exact (ExecIsolation.released_pipes safe (Bool.eq_false_iff.mpr held)).live found target

/-- The close keeps the row of a pipe with a read end held outside the model: the release
drops only pipes without one. -/
private theorem retainedOutside {k : KernelData} (free : VM.NoKvm k) (task : Task) (fd : Nat)
    (file : OpenFileId) (id : PipeId)
    (outside : LinuxLemmas.Pipe.externalPipeReader (VM.closeKernel k task fd file) id = true) :
    (VM.closeKernel k task fd file).pipe? id = k.pipe? id := by
  let closed := k.modifyFileTable task.fileTable (·.erase fd)
  have safe : VM.NoKvm closed := ⟨free.files,free.vms⟩
  by_cases held : closed.openFileHeld file = true
  · have eq : VM.closeKernel k task fd file = closed := ite_eq_left held
    rw [eq]; rfl
  · have eq : VM.closeKernel k task fd file = VM.releasedFileResources closed file := ite_eq_right held
    rw [eq] at outside ⊢
    rcases (ExecIsolation.released_pipes safe (Bool.eq_false_iff.mpr held)).queues id with same | gone
    · exact same
    · simp only [Std.TreeMap.get?_eq_getElem?] at gone
      simp [LinuxLemmas.Pipe.externalPipeReader, KernelData.pipe?, gone] at outside

/-- The input close keeps the queue row of a pipe whose reader is still open. -/
theorem inputClose_row {h s w u es answers input fd id} (inv : Invariant installed h s w)
    (mi : MachineInv s) (pend : Launch.PendingPipeClose input fd s)
    (step : Engine.step P s (.reply answers) = .next u es) (reader : u.external.pipeHasReader id = true) :
    u.external.pipe? id = s.external.pipe? id := by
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
  rcases ExecPipes.reader_cases (state := u) reader with ⟨readFile,rd,atRead,target,_⟩ | outside
  · rw [returned] at atRead ⊢
    change k.openFiles.openFiles.get? readFile = some rd at atRead
    have same : k.pipe? id = s.external.pipe? id := by
      cases closed with
      | badf _ _ => rfl
      | closed _ _ _ _ _ => exact retained inv.endpoint.noKvm _ _ _ readFile rd id atRead target
    exact same
  · rw [returned] at outside ⊢
    change LinuxLemmas.Pipe.externalPipeReader k id = true at outside
    have same : k.pipe? id = s.external.pipe? id := by
      cases closed with
      | badf _ _ => rfl
      | closed _ _ _ _ _ => exact retainedOutside inv.endpoint.noKvm _ _ _ id outside
    exact same

/-- The input close cannot discard the bytes of a pipe whose reader is still open. -/
theorem inputClose_bytes {h s w u es answers input fd id} (inv : Invariant installed h s w)
    (mi : MachineInv s) (pend : Launch.PendingPipeClose input fd s)
    (step : Engine.step P s (.reply answers) = .next u es) (reader : u.external.pipeHasReader id = true) :
    Llama2c.pipeBytes u id = Llama2c.pipeBytes s id := by
  simp only [Llama2c.pipeBytes,inputClose_row inv mi pend step reader]

/-- The fork sees the queue row the input close left on a pipe it still reads. -/
theorem InputCloseAt.row {h s i q pre close tail answers f input fd keys old id w}
    (cut : InputCloseAt h s i q pre close tail answers f input fd keys old)
    (inv : Invariant installed h s w) (src : SourceFacts h s) (reader : s.external.pipeHasReader id = true) :
    s.external.pipe? id = close.before.external.pipe? id := by
  obtain ⟨v,archive⟩ := inv.prefix pre.length close (by simp [cut.split])
  have prior : Invariant installed pre close.before v := by simpa [cut.split] using archive
  have ran := (last_segment (e := close) (cut.split ▸ inv.reached)).1
  have openAtClose := (congrArg (fun view => view.2.1 id) cut.observed).symm.trans reader
  have closed := inputClose_row prior (src.past cut.split).1.1 cut.pending (cut.decision ▸ ran) openAtClose
  have kept : s.external.pipes = close.after.external.pipes := congrArg (·.1) cut.observed
  have same : s.external.pipe? id = close.after.external.pipe? id := by
    simp only [KernelData.pipe?,kept]
  exact same.trans closed

theorem InputCloseAt.bytes {h s i q pre close tail answers f input fd keys old id w}
    (cut : InputCloseAt h s i q pre close tail answers f input fd keys old)
    (inv : Invariant installed h s w) (src : SourceFacts h s) (reader : s.external.pipeHasReader id = true) :
    Llama2c.pipeBytes s id = Llama2c.pipeBytes close.before id := by
  obtain ⟨v,archive⟩ := inv.prefix pre.length close (by simp [cut.split])
  have prior : Invariant installed pre close.before v := by simpa [cut.split] using archive
  have ran := (last_segment (e := close) (cut.split ▸ inv.reached)).1
  have openAtClose := (congrArg (fun view => view.2.1 id) cut.observed).symm.trans reader
  have closed := inputClose_bytes prior (src.past cut.split).1.1 cut.pending (cut.decision ▸ ran) openAtClose
  exact (Pid1OpenSites.Marker.queued_of_pipes (congrArg (·.1) cut.observed) id).trans closed

end ProvableZdr.Gate.Proof.Sub.ChildSetup
